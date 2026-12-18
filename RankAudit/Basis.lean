module
prelude
public import Init
@[expose] public section
namespace DPS48.Rank
set_option maxRecDepth 20000
set_option maxHeartbeats 0
inductive Tree where
 | nil
 | leaf (x : Nat)
 | node (l r : Tree)

def get : Tree → Nat → Nat
 | .nil, _ => 0
 | .leaf x, _ => x
 | .node l r, i => if Nat.beq (Nat.land i 1) 0 then get l (Nat.shiftRight i 1)
    else get r (Nat.shiftRight i 1)
/-- Two disjoint 4096-bit planes for +1 and -1. -/
def mask := Nat.sub (Nat.shiftLeft 1 4096) 1
def lo (x : Nat) := Nat.land x mask
def hi (x : Nat) := Nat.shiftRight x 4096
def pack (a b : Nat) := Nat.lor a (Nat.shiftLeft b 4096)
def neg (x : Nat) := pack (hi x) (lo x)
def add (x y : Nat) :=
  let v := Nat.xor x y
  Nat.lor (Nat.xor v (Nat.land v (neg v))) (neg (Nat.land x y))
/-- Outer product of masks with disjoint index digits. -/
def outer (x y : Nat) :=
  pack (Nat.add (Nat.mul (lo x) (lo y)) (Nat.mul (hi x) (hi y)))
       (Nat.add (Nat.mul (lo x) (hi y)) (Nat.mul (hi x) (lo y)))
def pure (a b c : Nat) := outer (outer a b) c

def point := (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 0x20005) (Tree.leaf 0x141041)) (Tree.node (Tree.leaf 0x88066608) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x4404) Tree.nil) (Tree.node (Tree.leaf 0x9040409e) Tree.nil))) (Tree.node (Tree.node (Tree.node (Tree.leaf 0x200000) Tree.nil) (Tree.node (Tree.leaf 0x4a40a4a) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x2000900) Tree.nil) (Tree.node (Tree.leaf 0x5450a9a) Tree.nil)))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 0x40000) (Tree.leaf 0x80c04000)) (Tree.node (Tree.leaf 0x4) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x8000600) Tree.nil) (Tree.node (Tree.leaf 0x88203390) Tree.nil))) (Tree.node (Tree.node (Tree.node (Tree.leaf 0x400090) Tree.nil) (Tree.node (Tree.leaf 0x111000) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x2000) Tree.nil) (Tree.node (Tree.leaf 0xaa40400e) Tree.nil))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 0x100000) (Tree.leaf 0x904020a)) (Tree.node (Tree.leaf 0x22209990) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x4000a) Tree.nil) (Tree.node (Tree.leaf 0x30b00) Tree.nil))) (Tree.node (Tree.node (Tree.node (Tree.leaf 0xa00040) Tree.nil) (Tree.node (Tree.leaf 0x1110000) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x60008) Tree.nil) (Tree.node (Tree.leaf 0x55002275) Tree.nil)))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 0x20000) (Tree.leaf 0x80493e94)) (Tree.node (Tree.leaf 0x200) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x200) Tree.nil) (Tree.node (Tree.leaf 0x252) Tree.nil))) (Tree.node (Tree.node (Tree.node (Tree.leaf 0x40000) Tree.nil) (Tree.node (Tree.leaf 0x90944049) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x888) Tree.nil) (Tree.node (Tree.leaf 0x59508480) Tree.nil)))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 0x1) (Tree.leaf 0x50848059)) (Tree.node (Tree.leaf 0x80000088) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x44099904) Tree.nil) (Tree.node (Tree.leaf 0x33018800) Tree.nil))) (Tree.node (Tree.node (Tree.node (Tree.leaf 0x2000000) Tree.nil) (Tree.node (Tree.leaf 0x4440000) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x20005000) Tree.nil) (Tree.node (Tree.leaf 0x81800c0) Tree.nil)))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 0x9990444) (Tree.leaf 0x40100)) (Tree.node (Tree.leaf 0x4940949) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0xa04440aa) Tree.nil) (Tree.node (Tree.leaf 0x30038b80) Tree.nil))) (Tree.node (Tree.node (Tree.node (Tree.leaf 0x22025505) Tree.nil) (Tree.node (Tree.leaf 0x1000000) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x40999044) Tree.nil) (Tree.node (Tree.leaf 0x4410014) Tree.nil))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 0x2000500) (Tree.leaf 0x30008e00)) (Tree.node (Tree.leaf 0x8880) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x2000500) Tree.nil) (Tree.node (Tree.leaf 0x888002) Tree.nil))) (Tree.node (Tree.node (Tree.node (Tree.leaf 0x6660888) Tree.nil) (Tree.node (Tree.leaf 0x10100001) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x99902220) Tree.nil) (Tree.node (Tree.leaf 0x9a05450a) Tree.nil)))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 0x900020) (Tree.leaf 0x80c04804)) (Tree.node (Tree.leaf 0x400000) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x44409990) Tree.nil) (Tree.node (Tree.leaf 0x700005) Tree.nil))) (Tree.node (Tree.node (Tree.node (Tree.leaf 0x44409990) Tree.nil) (Tree.node (Tree.leaf 0x8880000) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x55502220) Tree.nil) (Tree.node (Tree.leaf 0x23089812) Tree.nil))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 0x30004) (Tree.leaf 0x20109000)) (Tree.node (Tree.leaf 0x99904440) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x40009000) Tree.nil) (Tree.node (Tree.leaf 0x70300) Tree.nil))) (Tree.node (Tree.node (Tree.node (Tree.leaf 0x200000) Tree.nil) (Tree.node (Tree.leaf 0x40000044) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x80003000) Tree.nil) (Tree.node (Tree.leaf 0x1400c1) Tree.nil)))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 0x50002000) (Tree.leaf 0x8a002000)) (Tree.node (Tree.leaf 0x44033304) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x4000000) Tree.nil) (Tree.node (Tree.leaf 0x8a80) Tree.nil))) (Tree.node (Tree.node (Tree.node (Tree.leaf 0x1000) Tree.nil) (Tree.node (Tree.leaf 0x20299092) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x90002000) Tree.nil) (Tree.node (Tree.leaf 0x86804840) Tree.nil))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 0x2) (Tree.leaf 0xf0800040)) (Tree.node (Tree.leaf 0x88800000) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x40003000) Tree.nil) (Tree.node (Tree.leaf 0xee04) Tree.nil))) (Tree.node (Tree.node (Tree.node (Tree.leaf 0x22200) Tree.nil) (Tree.node (Tree.leaf 0x20000) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x10000000) Tree.nil) (Tree.node (Tree.leaf 0x10084800) Tree.nil)))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 0x40333044) (Tree.leaf 0x11544000)) (Tree.node (Tree.leaf 0x400404) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0xa0004000) Tree.nil) (Tree.node (Tree.leaf 0x3030010) Tree.nil))) (Tree.node (Tree.node (Tree.node (Tree.leaf 0x11010000) Tree.nil) (Tree.node (Tree.leaf 0x1110) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x2000) Tree.nil) (Tree.node (Tree.leaf 0xa1c04c1) Tree.nil)))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 0x500020) (Tree.leaf 0x90c1201c)) (Tree.node (Tree.leaf 0x444000) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x44049909) Tree.nil) (Tree.node (Tree.leaf 0x98904340) Tree.nil))) (Tree.node (Tree.node (Tree.node (Tree.leaf 0x88803330) Tree.nil) (Tree.node (Tree.leaf 0x8080080) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x99022209) Tree.nil) (Tree.node (Tree.leaf 0x10030300) Tree.nil)))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 0x80000) (Tree.leaf 0xf3840843)) (Tree.node (Tree.leaf 0x444) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x400000) Tree.nil) (Tree.node (Tree.leaf 0xee4000a0) Tree.nil))) (Tree.node (Tree.node (Tree.node (Tree.leaf 0x40999044) Tree.nil) (Tree.node (Tree.leaf 0x88033308) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x20009000) Tree.nil) (Tree.node (Tree.leaf 0xa0004040) Tree.nil))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 0x8000300) (Tree.leaf 0x2c4791a)) (Tree.node (Tree.leaf 0x4440aaa0) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0xaa04440a) Tree.nil) (Tree.node (Tree.leaf 0x30474300) Tree.nil))) (Tree.node (Tree.node (Tree.node (Tree.leaf 0x80) Tree.nil) (Tree.node (Tree.leaf 0x10) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x800000) Tree.nil) (Tree.node (Tree.leaf 0x99c44411) Tree.nil)))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 0x2220000) (Tree.leaf 0x2a808008)) (Tree.node (Tree.leaf 0x1110) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0xa000400) Tree.nil) (Tree.node (Tree.leaf 0x2007002) Tree.nil))) (Tree.node (Tree.node (Tree.node (Tree.leaf 0x800) Tree.nil) (Tree.node (Tree.leaf 0x88080) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x88000008) Tree.nil) (Tree.node (Tree.leaf 0x80484086) Tree.nil))))))))
def eigenspaces := (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 0x1a40c01e) (Tree.leaf 0x99a14440)) (Tree.node (Tree.leaf 0x33048883) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x10c04a1e) (Tree.leaf 0x554122a0)) (Tree.node (Tree.leaf 0x88843000) Tree.nil))) (Tree.node (Tree.node (Tree.node (Tree.leaf 0x4800125a) (Tree.leaf 0x24089080)) (Tree.node (Tree.leaf 0x44089916) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x10084a52) (Tree.leaf 0x94942049)) (Tree.node (Tree.leaf 0x98044619) Tree.nil)))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 0x1812c348) (Tree.leaf 0x22205594)) (Tree.node (Tree.leaf 0x40003844) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x181843c2) (Tree.leaf 0x99904424)) (Tree.node (Tree.leaf 0x33444803) Tree.nil))) (Tree.node (Tree.node (Tree.node (Tree.leaf 0x2c0781a) (Tree.leaf 0xa491494)) (Tree.node (Tree.leaf 0x16440899) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0xa1870c2) (Tree.leaf 0x1a080480)) (Tree.node (Tree.leaf 0x4461998) Tree.nil)))))

/- Each small matrix uses two 16-bit supports. The following checks work one
entry at a time with ordinary residues, independently of the 4,096-bit planes. -/
def digit (x i : Nat) :=
  Nat.land (Nat.shiftRight x i) 1 + 2 * Nat.land (Nat.shiftRight x (i+16)) 1
def core (m j : Nat) := get point (96 + 3*j + m)
def eig (m j : Nat) := get eigenspaces (8*m+j)
def dualRows := (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 0x3960000) (Tree.leaf 0x31)) (Tree.node (Tree.leaf 0xc20005) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x40392) (Tree.leaf 0x880011)) (Tree.node (Tree.leaf 0x500285) Tree.nil))) (Tree.node (Tree.node (Tree.node (Tree.leaf 0x880306) (Tree.leaf 0x40438)) (Tree.node (Tree.leaf 0x120001) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x3560088) (Tree.leaf 0x2080411)) (Tree.node (Tree.leaf 0x2010000) Tree.nil)))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 0x3460080) (Tree.leaf 0x8c0030)) (Tree.node (Tree.leaf 0x8410082) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x1800246) (Tree.leaf 0x40010)) (Tree.node (Tree.leaf 0xa0100d0) Tree.nil))) (Tree.node (Tree.node (Tree.node (Tree.leaf 0x3000086) (Tree.leaf 0x2300481)) (Tree.node (Tree.leaf 0x2150802) Tree.nil)) (Tree.node (Tree.node (Tree.leaf 0x2440192) (Tree.leaf 0x4800014)) (Tree.node (Tree.leaf 0xa000005) Tree.nil)))))
def dual (m j : Nat) := get dualRows (8*m+j)
def hh (m : Nat) := if m == 2 then 0x48483396 else 0x2244599a
def dotN (n : Nat) (x y : Nat → Nat) :=
  ((List.range n).foldl (fun s i => s + x i * y i) 0) % 3
def image (m x t : Nat) :=
  dotN 4 (fun k => digit (hh m) ((t/4)*4+k)) (fun k =>
    dotN 4 (fun j => digit x (4*k+j)) (fun j => digit (hh ((m+1)%3)) (4*j+t%4)))
def pick (m j : Nat) := (j%2) + (if m == 2 then 8 else 4) * (j%4/2)
def coeff (m j x : Nat) := dotN 16 (digit (dual m j)) (digit x)
def every (n : Nat) (p : Nat → Bool) := (List.range n).all p
def projected (m : Nat) := every 8 fun j =>
  let x := core m (pick m j)
  let s := if j < 4 then 1 else 2
  every 16 fun t =>
    digit (eig m j) t == (digit x t + s * image m x t) % 3 &&
    image m (eig m j) t == s * digit (eig m j) t % 3
def duality (m : Nat) := every 8 fun j => every 8 fun k =>
  coeff m j (eig m k) == (if j == k then 1 else 0)
def spans (m j : Nat) :=
  let x := core m j
  every 16 fun t =>
    digit x t == dotN 8 (fun k => coeff m k x) (fun k => digit (eig m k) t)
def smallValid (x : Nat) :=
  Nat.ble x 4294967295 && Nat.beq (Nat.land (Nat.land x 65535) (Nat.shiftRight x 16)) 0
theorem valid :
    every 144 (fun i => smallValid (get point i)) = true ∧
    every 24 (fun i => smallValid (get eigenspaces i) && smallValid (get dualRows i)) = true := by
  decide +kernel
theorem dualBasis : every 3 duality = true := by decide +kernel
theorem projected0 : projected 0 = true := by decide +kernel
theorem spans0_0 : every 4 (fun t => spans 0 (t+0)) = true := by decide +kernel
theorem spans0_4 : every 4 (fun t => spans 0 (t+4)) = true := by decide +kernel
theorem spans0_8 : every 4 (fun t => spans 0 (t+8)) = true := by decide +kernel
theorem spans0_12 : every 4 (fun t => spans 0 (t+12)) = true := by decide +kernel
theorem projected1 : projected 1 = true := by decide +kernel
theorem spans1_0 : every 4 (fun t => spans 1 (t+0)) = true := by decide +kernel
theorem spans1_4 : every 4 (fun t => spans 1 (t+4)) = true := by decide +kernel
theorem spans1_8 : every 4 (fun t => spans 1 (t+8)) = true := by decide +kernel
theorem spans1_12 : every 4 (fun t => spans 1 (t+12)) = true := by decide +kernel
theorem projected2 : projected 2 = true := by decide +kernel
theorem spans2_0 : every 4 (fun t => spans 2 (t+0)) = true := by decide +kernel
theorem spans2_4 : every 4 (fun t => spans 2 (t+4)) = true := by decide +kernel
theorem spans2_8 : every 4 (fun t => spans 2 (t+8)) = true := by decide +kernel
theorem spans2_12 : every 4 (fun t => spans 2 (t+12)) = true := by decide +kernel
#print axioms dualBasis
#print axioms projected2
#print axioms spans2_12
end DPS48.Rank
