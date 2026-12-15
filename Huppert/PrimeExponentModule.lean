import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# The actual module of a commutative group of prime exponent

Scalar multiplication is supplied by mathlib's `AddCommGroup.zmodModule`,
using the proved power identity.  The construction works over `ZMod n` for
every natural number n; when n is prime, the usual field instance turns it
into a vector space without any further hypothesis on the group.
-/

namespace Huppert

open scoped IsMulCommutative

variable {A : Type*} [Group A] [IsMulCommutative A]

/-- A commutative group whose elements satisfy `a ^ p = 1` has its actual
`ZMod p`-module structure after changing to additive notation. Install this
reducible non-instance with `letI := primeExponentModule p hpow`.

Primality is unnecessary for the module construction itself. To use this as
a vector space, also install `Fact p.Prime` from the proved prime hypothesis. -/
abbrev primeExponentModule (p : ℕ) (hpow : ∀ a : A, a ^ p = 1) :
    Module (ZMod p) (Additive A) :=
  AddCommGroup.zmodModule (fun a : Additive A => by
    change a.toMul ^ p = (1 : A)
    exact hpow a.toMul)

end Huppert
