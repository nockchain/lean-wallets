/-
  Wallet/Cheetah/Field.lean — Goldilocks F_p and F_p^6 = F_p[x]/(x^6 - 7), after three.hoon:1272-1470.
  Elements are `Nat`s / 6-tuples of `Nat`s, always reduced below `p` by the operations here.  All functions are total and
  executable.  Here `inv 0 = 0` by definition; the inverse is Fermat's
  little theorem, `a^(p^6-2)`, which agrees with the true inverse on every nonzero element.
-/
set_option autoImplicit false

namespace Wallet.Cheetah

/-- The Goldilocks prime `2^64 - 2^32 + 1`. -/
def p : Nat := 18446744069414584321

/-- Generic square-and-multiply by well-founded recursion on the exponent. -/
def powBy {α : Type} (mul : α → α → α) (one : α) (b : α) (e : Nat) : α :=
  if h : e = 0 then one
  else
    let r := powBy mul one (mul b b) (e / 2)
    if e % 2 = 1 then mul b r else r
termination_by e
decreasing_by omega

namespace Fp
def add (a b : Nat) : Nat := (a + b) % p
def sub (a b : Nat) : Nat := (a + (p - b % p)) % p
def mul (a b : Nat) : Nat := (a * b) % p
def neg (a : Nat) : Nat := (p - a % p) % p
def pow (a e : Nat) : Nat := powBy mul 1 (a % p) e
/-- Fermat inverse; `inv 0 = 0`. -/
def inv (a : Nat) : Nat := pow a (p - 2)
end Fp

/-- `f6lt`: `a0 + a1 x + ... + a5 x^5`, low degree first, `x^6 = 7`. -/
structure F6 where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  a5 : Nat
  deriving DecidableEq, Repr

namespace F6

def zero : F6 := ⟨0, 0, 0, 0, 0, 0⟩
def one : F6 := ⟨1, 0, 0, 0, 0, 0⟩

def toList (f : F6) : List Nat := [f.a0, f.a1, f.a2, f.a3, f.a4, f.a5]

/-- Build from a list of exactly six limbs (anything else gives `zero`; used for test data only). -/
def ofList : List Nat → F6
  | [a, b, c, d, e, f] => ⟨a % p, b % p, c % p, d % p, e % p, f % p⟩
  | _ => zero

def add (f g : F6) : F6 :=
  ⟨Fp.add f.a0 g.a0, Fp.add f.a1 g.a1, Fp.add f.a2 g.a2, Fp.add f.a3 g.a3, Fp.add f.a4 g.a4, Fp.add f.a5 g.a5⟩

def neg (f : F6) : F6 := ⟨Fp.neg f.a0, Fp.neg f.a1, Fp.neg f.a2, Fp.neg f.a3, Fp.neg f.a4, Fp.neg f.a5⟩

def sub (f g : F6) : F6 := add f (neg g)

/-- Scalar multiplication by a base-field element (`f6-scal`). -/
def scal (c : Nat) (f : F6) : F6 :=
  ⟨Fp.mul c f.a0, Fp.mul c f.a1, Fp.mul c f.a2, Fp.mul c f.a3, Fp.mul c f.a4, Fp.mul c f.a5⟩

/-- Schoolbook product, reducing `x^(6+k) = 7 x^k`. -/
def mul (f g : F6) : F6 :=
  let a := f.toList
  let b := g.toList
  let c : Nat → Nat := fun k =>
    -- coefficient of x^k (k < 6): sum_{i+j=k} a_i b_j + 7 * sum_{i+j=k+6} a_i b_j
    let lo := (List.range 6).foldl (fun acc i => if i ≤ k then acc + a.getD i 0 * b.getD (k - i) 0 else acc) 0
    let hi := (List.range 6).foldl
      (fun acc i => if i ≥ k + 1 ∧ i ≤ k + 6 then acc + a.getD i 0 * b.getD (k + 6 - i) 0 else acc) 0
    (lo + 7 * hi) % p
  ⟨c 0, c 1, c 2, c 3, c 4, c 5⟩

def square (f : F6) : F6 := mul f f

def pow (f : F6) (e : Nat) : F6 := powBy mul one f e

/-- Inverse as `f^(p^6 - 2)` (the group of units has order `p^6 - 1`); `inv zero = zero`. -/
def inv (f : F6) : F6 := pow f (p ^ 6 - 2)

def div (f g : F6) : F6 := mul f (inv g)

end F6
end Wallet.Cheetah
