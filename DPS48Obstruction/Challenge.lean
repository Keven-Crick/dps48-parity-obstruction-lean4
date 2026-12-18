module
prelude
public import Init

/-!
Challenge with complete proofs. Keven Crick. Apache-2.0. A parity obstruction for *paired* decompositions.
The field with two elements uses Bool, XOR for addition and AND for multiplication.
The tensor is a function of three ordered pairs. Equality means all 4096 coordinates.
-/
@[expose] public section
namespace DPS48
abbrev I := Fin 4
abbrev Edge := I × I
abbrev Mat := Edge → Bool
abbrev Tensor (R : Type) := Edge → Edge → Edge → R

/-- Four-term sum in the binary field. -/
def sum4 (f : I → Bool) := (f 0 ^^ f 1) ^^ (f 2 ^^ f 3)
/-- The off-diagonal matrix I + 11ᵀ. -/
def star : Mat := fun (i,j) => i != j
def ell (i : I) := i == 0 || i == 1
def right (i : I) := i == 0 || i == 2
def mv (A : Mat) (v : I → Bool) (i : I) := sum4 fun j => A (i,j) && v j
def mm (A B : Mat) : Mat := fun (i,j) => sum4 fun k => A (i,k) && B (k,j)
def conj (A : Mat) := mm (mm star A) star
def unit (i j : I) : Mat := fun (a,b) => a == i && b == j
def product (A B C : Mat) : Tensor Bool := fun x y z => A x && B y && C z
/-- The actual 64 basis products Eij ⊗ Ejk ⊗ Eki. -/
def target : Tensor Bool := fun x y z =>
  sum4 fun i => sum4 fun j => sum4 fun k =>
    product (unit i j) (unit j k) (unit k i) x y z
/-- Contraction with ell and right, written in its four nonzero positions. -/
def phi (A : Mat) := (A (0,0) ^^ A (0,2)) ^^ (A (1,0) ^^ A (1,2))
def Lambda (t : Tensor Bool) := phi fun x => phi fun y => phi fun z => t x y z
def plus (t u : Tensor Bool) : Tensor Bool := fun x y z => t x y z ^^ u x y z
def together (A B C : Mat) :=
  plus (product A B C) (product (conj A) (conj B) (conj C))
def total : List (Tensor Bool) → Tensor Bool
  | [] => fun _ _ _ => false
  | t :: ts => plus t (total ts)

/-- All finite-vector facts, including symmetry and the inverse identity. -/
theorem fixedVectors :
    (∀ i j, mm star star (i,j) = (i == j)) ∧
    (∀ i j, star (i,j) = star (j,i)) ∧
    (∀ i, mv star ell i = ell i) ∧ (∀ i, mv star right i = right i) ∧
    sum4 (fun i => ell i && right i) = true := by decide

theorem phi_formula (A : Mat) :
    phi A = sum4 (fun i => ell i && mv A right i) := by
  simp [sum4, mv, phi, ell, right]

theorem right_step (A : Mat) (i : I) :
    (mm A star (i,0) ^^ mm A star (i,2)) = (A (i,0) ^^ A (i,2)) := by
  simp [mm, sum4, star]
  <;> generalize A (i,0) = a
  <;> generalize A (i,1) = b
  <;> generalize A (i,2) = c
  <;> generalize A (i,3) = d
  <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem left_step (A : Mat) (j : I) :
    (mm star A (0,j) ^^ mm star A (1,j)) = (A (0,j) ^^ A (1,j)) := by
  simp [mm, sum4, star]
  <;> generalize A (0,j) = a
  <;> generalize A (1,j) = b
  <;> generalize A (2,j) = c
  <;> generalize A (3,j) = d
  <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem swap4 (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem invariant (A : Mat) : phi (conj A) = phi A := by
  unfold phi conj
  rw [right_step, right_step, swap4, left_step, left_step, swap4]

theorem phi_add (A B : Mat) :
    phi (fun x => A x ^^ B x) = (phi A ^^ phi B) := by
  unfold phi
  rw [swap4 (A (0,0)), swap4 (A (1,0)), swap4]

theorem linearity (t u : Tensor Bool) :
    Lambda (plus t u) = (Lambda t ^^ Lambda u) := by
  unfold Lambda plus
  simp only [phi_add]

theorem phi_smul (c : Bool) (A : Mat) :
    phi (fun x => c && A x) = (c && phi A) := by
  cases c <;> simp [phi]

theorem phi_mul (A : Mat) (c : Bool) :
    phi (fun x => A x && c) = (phi A && c) := by
  cases c <;> simp [phi]

theorem trilinear (A B C : Mat) :
    Lambda (product A B C) = (phi A && phi B && phi C) := by
  unfold Lambda product
  simp only [phi_smul, phi_mul]

theorem pair_zero (A B C : Mat) : Lambda (together A B C) = false := by
  unfold together
  rw [linearity, trilinear, trilinear, invariant, invariant, invariant, Bool.xor_self]

theorem target_one : Lambda target = true := by
  set_option maxHeartbeats 2000000 in
    decide +kernel

/-- Each member is one pair. The two pure summands may have arbitrary matrices. -/
def IsPair (p : Tensor Bool) : Prop := ∃ A B C : Mat, p = together A B C

theorem paired_zero (ps : List (Tensor Bool)) (hp : ∀ p ∈ ps, IsPair p) :
    Lambda (total ps) = false := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨A,B,C,rfl⟩ := hp p (by simp)
    rw [total, linearity, pair_zero, ih (by intro x hx; apply hp; simp [hx])]
    rfl

theorem noPaired48 (ps : List (Tensor Bool)) (_size : ps.length = 24)
    (hp : ∀ p ∈ ps, IsPair p) : total ps ≠ target := by
  intro h
  have e : true = false := target_one.symm.trans ((congrArg Lambda h).symm.trans (paired_zero ps hp))
  exact Bool.noConfusion e

/-- A ring map to the two-element field. This does not follow just from residue
characteristic two. In particular a residue map to a field of order four will not do. -/
structure BinaryMap (R : Type) [Lean.Grind.CommRing R] where
  val : R → Bool
  zero : val 0 = false
  one : val 1 = true
  add : ∀ x y, val (x+y) = (val x ^^ val y)
  mul : ∀ x y, val (x*y) = (val x && val y)

theorem parity_cases (x : Int) : x%2 = 0 ∨ x%2 = 1 := by omega

def parity : BinaryMap Int where
  val x := x%2 == 1
  zero := rfl
  one := rfl
  add x y := by
    rw [Int.add_emod]
    rcases parity_cases x with hx|hx <;> rcases parity_cases y with hy|hy <;>
      rw [hx,hy] <;> rfl
  mul x y := by
    rw [Int.mul_emod]
    rcases parity_cases x with hx|hx <;> rcases parity_cases y with hy|hy <;>
      rw [hx,hy] <;> rfl

section Lift
variable {R : Type} [Lean.Grind.CommRing R]
def red (ρ : BinaryMap R) (p : Tensor R) : Tensor Bool := fun x y z => ρ.val (p x y z)
def totalR : List (Tensor R) → Tensor R
  | [] => fun _ _ _ => 0
  | t :: ts => fun x y z => t x y z + totalR ts x y z
/-- The 0/1 lift of the multiplication tensor, including all zero coefficients. -/
def targetR (R : Type) [Lean.Grind.CommRing R] : Tensor R :=
  fun x y z => if target x y z then 1 else 0

theorem red_total (ρ : BinaryMap R) (ps : List (Tensor R)) :
    red ρ (totalR ps) = total (ps.map (red ρ)) := by
  induction ps with
  | nil => funext x y z; exact ρ.zero
  | cons p ps ih =>
    rw [List.map_cons, total, ← ih]
    funext x y z
    exact ρ.add _ _

theorem noLift (ρ : BinaryMap R) (ps : List (Tensor R)) (size : ps.length = 24)
    (pairs : ∀ p ∈ ps, IsPair (red ρ p)) : totalR ps ≠ targetR R := by
  intro h
  apply noPaired48 (ps.map (red ρ)) (by simp [size])
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact pairs p hp
  · rw [← red_total, h]
    funext x y z
    simp only [red, targetR]
    cases target x y z <;> simp [ρ.zero, ρ.one]

theorem noInteger (ps : List (Tensor Int)) (size : ps.length = 24)
    (pairs : ∀ p ∈ ps, IsPair (fun x y z => p x y z % 2 == 1)) : totalR ps ≠ targetR Int :=
  noLift parity ps size pairs
end Lift

section Chart
variable {R : Type} [Lean.Grind.CommRing R]
abbrev M4 (R : Type) := I → I → R
def row (a b c d : R) (i : I) := match i.val with
  | 0 => a | 1 => b | 2 => c | _ => d
def mat4 (a b c d : I → R) (i : I) := match i.val with
  | 0 => a | 1 => b | 2 => c | _ => d
def dot (x y : I → R) := x 0*y 0 + x 1*y 1 + x 2*y 2 + x 3*y 3
def times (A B : M4 R) : M4 R := fun i j => dot (A i) (fun k => B k j)
def diag4 (x : I → R) : M4 R := fun i j => if i = j then x i else 0
def delta (a b : R) := 1 - b + a
def K (a b : R) : M4 R :=
  mat4 (row 0 1 1 1) (row (-1) 0 a b) (row (-1) (-a) 0 1) (row (-1) (-b) (-1) 0)
def H (a b : R) := times (K a b) (diag4 (row (-(a*b)) 1 (-b) a))
def minor (A : M4 R) (i j k : I) :=
  A 1 i * (A 2 j * A 3 k - A 2 k * A 3 j)
  - A 1 j * (A 2 i * A 3 k - A 2 k * A 3 i)
  + A 1 k * (A 2 i * A 3 j - A 2 j * A 3 i)
def det4 (A : M4 R) :=
  A 0 0 * minor A 1 2 3 - A 0 1 * minor A 0 2 3 +
  A 0 2 * minor A 0 1 3 - A 0 3 * minor A 0 1 2

theorem detK (a b : R) : det4 (K a b) = (delta a b)^2 := by
  simp [det4, minor, K, mat4, row, delta]
  <;> grind

theorem four {p : I → Prop} (a : p 0) (b : p 1) (c : p 2) (d : p 3) :
    ∀ i, p i := by
  intro i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : I, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
  rcases h with rfl|rfl|rfl|rfl <;> assumption

set_option maxHeartbeats 4000000 in
theorem squareH (a b : R) :
    times (H a b) (H a b) = diag4 (fun _ => a*b*delta a b) := by
  funext i j
  revert i j
  apply four <;> apply four <;>
    simp [H, K, times, dot, diag4, row, mat4, delta] <;> grind

/-- The inverse of K, with the explicit argument d representing 1/Δ. -/
def Ki (a b d : R) : M4 R :=
  mat4 (row 0 (-d) (b*d) (-(a*d))) (row d 0 (-d) d)
       (row (-(b*d)) d 0 (-d)) (row (a*d) (-d) d 0)

set_option maxHeartbeats 4000000 in
theorem inverseK (a b d : R) (hd : delta a b * d = 1) :
    times (K a b) (Ki a b d) = diag4 (fun _ => 1) ∧
    times (Ki a b d) (K a b) = diag4 (fun _ => 1) := by
  unfold delta at hd
  constructor <;> funext i j <;> revert i j <;>
    apply four <;> apply four <;> simp [K, Ki, times, dot, diag4, row, mat4] <;> grind

/-- Only the unit criterion for a local ring with binary residue is needed. -/
def IsUnitR (a : R) := ∃ b : R, a*b = 1
def LocalAtTwo (ρ : BinaryMap R) := ∀ x, ρ.val x = true → IsUnitR x

theorem unit_image (ρ : BinaryMap R) (a : R) (u : IsUnitR a) : ρ.val a = true := by
  obtain ⟨c, h⟩ := u
  have hc := ρ.mul a c
  rw [h, ρ.one] at hc
  cases ha : ρ.val a
  · rw [ha] at hc
    contradiction
  · rfl

theorem red_neg (ρ : BinaryMap R) (a : R) : ρ.val (-a) = ρ.val a := by
  have h := ρ.add a (-a)
  rw [show a + -a = 0 by grind, ρ.zero] at h
  cases ha : ρ.val a <;> cases hb : ρ.val (-a) <;> simp_all

/-- In coordinates of the first lattice basis, the s-th column of the
integral projector v eₛᵀ / vₛ has entries qᵢ satisfying qᵢ vₛ = vᵢ. -/
structure ProjectorChart (V : M4 R) : Prop where
  primitive : ∀ j, ∃ i, IsUnitR (V i j)
  integral : ∀ j s, V s j ≠ 0 → ∀ i, ∃ q, q * V s j = V i j

theorem entry_unit (V : M4 R) (h : ProjectorChart V) (s j : I) (nz : V s j ≠ 0) :
    IsUnitR (V s j) := by
  obtain ⟨i, t, hi⟩ := h.primitive j
  obtain ⟨q, hq⟩ := h.integral j s nz i
  exact ⟨q*t, by grind⟩

/-- Seven tree entries force all eight row and column scales to be units
after one common scaling has been fixed. -/
theorem tree_units (ρ : BinaryMap R) (local2 : LocalAtTwo ρ)
    (V : M4 R) (h : ProjectorChart V) (a b : R) (u v : I → R)
    (gauge : ∀ i j, V i j = u i * K a b i j * v j)
    (nz : ∀ i j, i ≠ j → V i j ≠ 0) :
    (∀ i, IsUnitR (u i)) ∧ (∀ i, IsUnitR (v i)) ∧ IsUnitR a ∧ IsUnitR b := by
  have hd (i j : I) (e : i ≠ j) :
      ρ.val (u i) = true ∧ ρ.val (K a b i j) = true ∧ ρ.val (v j) = true := by
    have hu := unit_image ρ _ (entry_unit V h i j (nz i j e))
    rw [gauge, ρ.mul, ρ.mul] at hu
    simp only [Bool.and_eq_true] at hu
    exact ⟨hu.1.1, hu.1.2, hu.2⟩
  refine ⟨?_, ?_, local2 _ (hd 1 2 (by decide)).2.1, local2 _ (hd 1 3 (by decide)).2.1⟩
  · intro i
    by_cases e : i = 0
    · subst i; exact local2 _ (hd 0 1 (by decide)).1
    · exact local2 _ (hd i 0 e).1
  · intro j
    by_cases e : j = 0
    · subst j; exact local2 _ (hd 1 0 (by decide)).2.2
    · exact local2 _ (hd 0 j (Ne.symm e)).2.2

set_option maxHeartbeats 2000000 in
theorem reduceH (ρ : BinaryMap R) (local2 : LocalAtTwo ρ)
    (a b : R) (ua : IsUnitR a) (ub : IsUnitR b) :
    IsUnitR (delta a b) ∧ IsUnitR (a*b*delta a b) ∧
    (∀ i j, ρ.val (H a b i j) = star (i,j)) := by
  have ra := unit_image ρ a ua
  have rb := unit_image ρ b ub
  have rd : ρ.val (delta a b) = true := by
    rw [show delta a b = 1 + -b + a by unfold delta; grind,
      ρ.add, ρ.add, red_neg, ρ.one, ra, rb]
    rfl
  refine ⟨local2 _ rd, local2 _ ?_, ?_⟩
  · rw [ρ.mul, ρ.mul, ra, rb, rd]; rfl
  · apply four <;> apply four <;>
      simp [H, times, dot, diag4, row, mat4, K, ρ.add, ρ.mul, ρ.zero,
        ρ.one, red_neg, ra, rb, star]

/-- The normalized frames at the three spaces. The reciprocal parameter is
determined uniquely, so there are only two free coefficients per space. -/
structure Frame (R : Type) [Lean.Grind.CommRing R] where
  a : R
  b : R
  d : R
  aUnit : IsUnitR a
  bUnit : IsUnitR b
  invDelta : delta a b * d = 1

def coordinate (i : I) : I → R := fun j => if i = j then 1 else 0

/-- Internal indices are positions in the two concatenated frame matrices. -/
def column (f : Frame R) (i : Fin 8) : I → R :=
  let j : I := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
  if i.val < 4 then coordinate j else fun t => K f.a f.b t j
def covector (f : Frame R) (i : Fin 8) : I → R :=
  let j : I := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
  if i.val < 4 then coordinate j else Ki f.a f.b f.d j

/-- A labeled triple after reindexing each column by position in X.
The row labels are converted separately in yPos. -/
abbrev Label := Fin 8 × Fin 8 × Fin 8
def mate (i : Fin 8) : Fin 8 := ⟨(i.val + 4) % 8, Nat.mod_lt _ (by decide)⟩
def row8 (a b c d : Fin 8) (i : I) := match i.val with
  | 0 => a | 1 => b | 2 => c | _ => d
def triples : List Label := [
  (0, 0, 0), (1, 1, 0), (2, 2, 0), (3, 7, 0),
  (0, 6, 1), (7, 1, 1), (2, 4, 1), (5, 7, 1),
  (1, 3, 5), (6, 0, 5), (4, 2, 5), (3, 5, 5),
  (0, 3, 2), (5, 2, 2), (6, 1, 2), (3, 4, 2),
  (2, 3, 3), (5, 0, 3), (4, 1, 3), (3, 6, 3),
  (7, 3, 4), (5, 5, 4), (6, 6, 4), (4, 4, 4),
  (0, 5, 7), (7, 2, 7), (1, 4, 7), (6, 7, 7),
  (7, 0, 6), (1, 6, 6), (2, 5, 6), (4, 7, 6)]
def yPos (m : Fin 3) (j : Fin 8) : Fin 8 :=
  let t : Fin 4 := ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩
  let x : Fin 8 := match m.val with
    | 0 => row8 0 1 2 7 t
    | 1 => row8 7 1 4 6 t
    | _ => row8 7 0 6 5 t
  if j.val < 4 then x else mate x
def labelAt (t : Label) (m : Fin 3) : Fin 8 := match m.val with
  | 0 => t.1 | 1 => t.2.1 | _ => t.2.2
def partner (t : Label) : Label := (mate t.1, mate t.2.1, mate t.2.2)
def supported (i j : Fin 8) : Bool :=
  if (i.val < 4) = (j.val < 4) then i == j else (i.val % 4 != j.val % 4)
def edgeAt (t : Label) (m : Fin 3) :=
  (labelAt t m, yPos m (labelAt t (m+1)))

/- The frame support and complement action, exhaustively checked on the 32 labels. -/
set_option maxHeartbeats 2000000 in
theorem outerTable :
    triples.length = 32 ∧ triples.Nodup ∧
    (triples.all fun t => (triples.contains (partner t) && partner t != t &&
      partner (partner t) == t)) = true ∧
    ∀ m : Fin 3, (triples.map (fun t => edgeAt t m)).Nodup ∧
      (triples.all fun t => supported (edgeAt t m).1 (edgeAt t m).2) = true := by
  decide +kernel

/-- In a coefficient field, inv denotes reciprocal. Only the values on
the 32 nonzero incidences are used. -/
def factor (F : Fin 3 → Frame R) (inv : R → R) (t : Label) (m : Fin 3) : Edge → R :=
  let x := column (F m) (labelAt t m)
  let y := covector (F m) (yPos m (labelAt t (m+1)))
  let v := covector (F (m+1)) (yPos (m+1) (labelAt t (m+2)))
  fun (i,j) => x i * v j * inv (dot y x)

def outerTerm (F : Fin 3 → Frame R) (inv : R → R) (t : Label) : Tensor R :=
  fun x y z => factor F inv t 0 x * factor F inv t 1 y * factor F inv t 2 z

def skeleton (F : Fin 3 → Frame R) (inv : R → R) : Tensor R :=
  totalR (triples.map (outerTerm F inv))

theorem frameReduction (ρ : BinaryMap R) (local2 : LocalAtTwo ρ)
    (a b : R) (V : M4 R) (h : ProjectorChart V)
    (u v : I → R) (gauge : ∀ i j, V i j = u i * K a b i j * v j)
    (nz : ∀ i j, i ≠ j → V i j ≠ 0) :
    IsUnitR a ∧ IsUnitR b ∧ IsUnitR (delta a b) ∧ IsUnitR (a*b*delta a b) ∧
    (∀ i j, ρ.val (H a b i j) = star (i,j)) := by
  obtain ⟨_,_,ua,ub⟩ := tree_units ρ local2 V h a b u v gauge nz
  exact ⟨ua,ub,reduceH ρ local2 a b ua ub⟩

end Chart

theorem select4 (a : I) (f : I → Bool) :
    sum4 (fun i => (a == i) && f i) = f a := by
  have h : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 :=
    (by decide : ∀ j : I, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) a
  rcases h with rfl|rfl|rfl|rfl <;> simp [sum4]

theorem pull4 (a : Bool) (f : I → Bool) :
    sum4 (fun i => a && f i) = (a && sum4 f) := by
  cases a <;> simp [sum4]

theorem brent (a b c d e f : I) :
    target (a,b) (c,d) (e,f) = ((b == c) && (d == e) && (f == a)) := by
  have atom (i j k : I) :
      product (unit i j) (unit j k) (unit k i) (a,b) (c,d) (e,f) =
      ((a == i) && ((c == j) && ((e == k) && ((b == j) && (d == k) && (f == i))))) := by
    simp only [product, unit, Bool.and_left_comm, Bool.and_comm]
  unfold target
  simp only [atom, pull4, select4]


theorem targetCube :
    let d := sum4 fun i => ell i && right i
    Lambda target = (d && d && d) := by
  exact target_one

section
variable {R F : Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing F]

theorem unitProd {s t : R} (u : IsUnitR s) (v : IsUnitR t) : IsUnitR (s*t) := by
  obtain ⟨x, hx⟩ := u
  obtain ⟨y, hy⟩ := v
  exact ⟨x*y, by grind⟩

theorem descendRatio (f : R → F) (f1 : f 1 = 1) (fm : ∀ x y, f (x*y) = f x * f y)
    {s t : R} (u : IsUnitR s) (v : IsUnitR t) (z : F) (h : f s = z * f t) :
    ∃ w, IsUnitR w ∧ f w = z := by
  obtain ⟨b, hb⟩ := v
  have e : f t * f b = 1 := by rw [← fm, hb, f1]
  refine ⟨s*b, unitProd u ⟨t, by grind⟩, ?_⟩
  rw [fm, h]
  grind

/- A and B can initially be nonintegral. The hypotheses concern only the
primitive frame in a lattice basis and its incidence projectors. -/
set_option maxHeartbeats 3000000 in
theorem descendFrame (ρ : BinaryMap R) (local2 : LocalAtTwo ρ)
    (f : R → F) (f1 : f 1 = 1) (fm : ∀ x y, f (x*y) = f x * f y)
    (V : M4 R) (h : ProjectorChart V) (nz : ∀ i j, i ≠ j → V i j ≠ 0)
    (A B : F) (u v : I → F) (gauge : ∀ i j, f (V i j) = u i * K A B i j * v j) :
    ∃ a b : R, f a = A ∧ f b = B ∧ IsUnitR a ∧ IsUnitR b ∧
      IsUnitR (delta a b) ∧ IsUnitR (a*b*delta a b) ∧
      (∀ i j, ρ.val (H a b i j) = star (i,j)) := by
  have unitAt (i j : I) (n : i ≠ j) := entry_unit V h i j (nz i j n)
  have bNum := unitProd (unitAt 1 3 (by decide)) (unitAt 2 0 (by decide))
  have den := unitProd (unitAt 1 0 (by decide)) (unitAt 2 3 (by decide))
  have aNum := unitProd (unitProd (unitAt 1 2 (by decide)) (unitAt 2 0 (by decide)))
      (unitAt 0 3 (by decide))
  have aDen := unitProd den (unitAt 0 2 (by decide))
  obtain ⟨b, ub, eb⟩ := descendRatio f f1 fm bNum den B (by
    simp [fm, gauge, K, mat4, row]
    grind)
  obtain ⟨a, ua, ea⟩ := descendRatio f f1 fm aNum aDen A (by
    simp [fm, gauge, K, mat4, row]
    grind)
  exact ⟨a,b,ea,eb,ua,ub,reduceH ρ local2 a b ua ub⟩
end

set_option maxHeartbeats 16000000
def slot (i : Fin 8) : I := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
def binaryLine (i : Fin 8) (j : I) :=
  if i.val < 4 then slot i == j else slot i != j
def binaryMat (i j : Fin 8) : Mat := fun (x,y) => binaryLine i x && binaryLine j y
def outerBit (t : Label) (m : Fin 3) :=
  binaryMat (labelAt t m) (yPos (m+1) (labelAt t (m+2)))
def bitTerm (t : Label) := product (outerBit t 0) (outerBit t 1) (outerBit t 2)

theorem binaryAction : ∀ i j : Fin 8, ∀ x y : I,
    conj (binaryMat i j) (x,y) = binaryMat (mate i) (mate j) (x,y) := by
  decide +kernel

theorem bitAction (t : Label) (m : Fin 3) :
    conj (outerBit t m) = outerBit (partner t) m := by
  have lab (n : Fin 3) : labelAt (partner t) n = mate (labelAt t n) := by
    have h : n = 0 ∨ n = 1 ∨ n = 2 :=
      (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) n
    rcases h with rfl|rfl|rfl <;> rfl
  have pos : ∀ n i, yPos n (mate i) = mate (yPos n i) := by decide +kernel
  funext ⟨x,y⟩
  unfold outerBit
  rw [lab, lab, pos]
  exact binaryAction _ _ x y

theorem bitPair (t : Label) :
    IsPair (plus (bitTerm t) (bitTerm (partner t))) := by
  refine ⟨outerBit t 0,outerBit t 1,outerBit t 2,?_⟩
  unfold bitTerm together
  rw [bitAction, bitAction, bitAction]

variable {R : Type} [Lean.Grind.CommRing R]
theorem redLines (ρ : BinaryMap R) (f : Frame R) (i : Fin 8) (j : I) :
    ρ.val (column f i j) = binaryLine i j ∧
    ρ.val (covector f i j) = binaryLine i j := by
  have ha := unit_image ρ _ f.aUnit
  have hb := unit_image ρ _ f.bUnit
  have hd := unit_image ρ f.d ⟨delta f.a f.b, by
    have := f.invDelta
    grind⟩
  have cross : ∀ x y : I, ρ.val (K f.a f.b y x) = (x != y) ∧
      ρ.val (Ki f.a f.b f.d x y) = (x != y) := by
    apply four <;> apply four <;>
      simp [K, Ki, row, mat4, ρ.zero, ρ.one, red_neg, ρ.mul, ha, hb, hd]
  by_cases e : i.val < 4
  · have h : ρ.val (coordinate (slot i) j) = (slot i == j) := by
      by_cases t : slot i = j <;> simp [coordinate, t, ρ.one, ρ.zero]
    simp only [column, covector, binaryLine, ite_eq_left e]
    exact ⟨h,h⟩
  · simp only [column, covector, binaryLine, ite_eq_right e]
    exact cross (slot i) j

def incidence (F : Fin 3 → Frame R) (t : Label) (m : Fin 3) :=
  dot (covector (F m) (yPos m (labelAt t (m+1)))) (column (F m) (labelAt t m))

def Reciprocals (F : Fin 3 → Frame R) (inv : R → R) :=
  ∀ t ∈ triples, ∀ m, inv (incidence F t m) * incidence F t m = 1

theorem redOuter (ρ : BinaryMap R) (F : Fin 3 → Frame R) (inv : R → R)
    (hi : Reciprocals F inv) (t : Label) (ht : t ∈ triples) :
    red ρ (outerTerm F inv t) = bitTerm t := by
  have hf (m : Fin 3) (e : Edge) : ρ.val (factor F inv t m e) = outerBit t m e := by
    obtain ⟨i,j⟩ := e
    have u := unit_image ρ _ (show IsUnitR (inv (incidence F t m)) from
      ⟨incidence F t m, hi t ht m⟩)
    unfold incidence at u
    simp only [factor, ρ.mul, (redLines ρ _ _ _).1, (redLines ρ _ _ _).2, u,
      Bool.and_true, outerBit, binaryMat]
  funext x y z
  simp only [red, outerTerm, ρ.mul, hf, bitTerm, product]

def values (ts : List Label) : Bool :=
  ts.foldr (fun t z => (phi (outerBit t 0) && phi (outerBit t 1) && phi (outerBit t 2)) ^^ z) false

theorem outerZero (ρ : BinaryMap R) (F : Fin 3 → Frame R) (inv : R → R)
    (hi : Reciprocals F inv) : Lambda (red ρ (skeleton F inv)) = false := by
  have ev (ts : List Label) (hs : ∀ t ∈ ts, t ∈ triples) :
      Lambda (total ((ts.map (outerTerm F inv)).map (red ρ))) = values ts := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.map_cons, List.map_cons, total, linearity, redOuter ρ F inv hi t (hs t (by simp)),
          bitTerm, trilinear, ih (by intro u hu; exact hs u (by simp [hu]))]
      rfl
  rw [skeleton, red_total, ev triples (by simp)]
  decide +kernel

/-- Only eight core pair sums are needed once the outer frame is specified. -/
theorem noPairedCore (ρ : BinaryMap R) (F : Fin 3 → Frame R) (inv : R → R)
    (hi : Reciprocals F inv) (ps : List (Tensor R)) (_size : ps.length = 8)
    (hp : ∀ p ∈ ps, IsPair (red ρ p)) :
    (fun x y z => skeleton F inv x y z + totalR ps x y z) ≠ targetR R := by
  intro h
  have eq : plus (red ρ (skeleton F inv)) (red ρ (totalR ps)) = target := by
    funext x y z
    unfold plus red
    rw [← ρ.add, show skeleton F inv x y z + totalR ps x y z = targetR R x y z from
      congrFun (congrFun (congrFun h x) y) z]
    unfold targetR
    cases target x y z <;> simp [ρ.zero, ρ.one]
  have hc : ∀ q ∈ ps.map (red ρ), IsPair q := by
    intro q hq
    obtain ⟨p, hmem, rfl⟩ := List.mem_map.mp hq
    exact hp p hmem
  have e := congrArg Lambda eq
  rw [linearity, outerZero ρ F inv hi, red_total, paired_zero _ hc, target_one] at e
  contradiction

end DPS48
