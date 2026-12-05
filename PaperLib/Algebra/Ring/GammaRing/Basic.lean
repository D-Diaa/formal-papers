module

public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# $\Gamma$-Rings of Barnes and Nobusawa

Foundational algebraic theory of $\Gamma$-rings in the sense of Nobusawa (1964) and Barnes (1966)
on genuine additive commutative group carriers:

1. **Barnes and Nobusawa $\Gamma$-rings (`PaperLib.GammaRing`, `PaperLib.NobusawaGammaRing`)**:
   ternary $\Gamma$-multiplication $\mathrm{gmul} : M \to \Gamma \to M \to M$, bundled tri-additive
   homomorphism `PaperLib.GammaRing.gmulAddHom`, zero/negation/subtraction/scalar/finite-sum laws,
   and Nobusawa's duality theorem (`PaperLib.NobusawaGammaRing.dualGammaRing`).
2. **Iterated alternating $\Gamma$-products (`PaperLib.GammaRing.gmulChain`,
   `PaperLib.GammaRing.gmulSeq`)**: alternating chains $x_0 \gamma_0 x_1 \cdots \gamma_{m-1} x_m$
   and general-length products with `Fin.snoc` and `Fin.cons` recursion, zero-factor annihilation,
   and coordinatewise `Function.update` additivity.
3. **$\gamma$-Unities and $\gamma$-idempotents (`PaperLib.GammaRing.IsGammaUnity`,
   `PaperLib.GammaRing.IsGammaIdempotent`, `PaperLib.GammaRing.IsNontrivialGammaIdempotent`)**:
   two-sided $\gamma$-unities, uniqueness of $\gamma$-unities, nonzero $\gamma$-idempotents, and
   nontrivial $\gamma$-idempotents.
4. **Canonical carriers and separation benchmarks**: global instances on rectangular matrices
   (`PaperLib.Matrix.instGammaRing`, `PaperLib.Matrix.instNobusawaGammaRing`), linear maps
   (`PaperLib.LinearMap.instGammaRing`), and binary products (`PaperLib.Prod.instGammaRing`,
   `PaperLib.Prod.instNobusawaGammaRing`), scoped self and algebra instances
   (`PaperLib.GammaRing.ofNonUnitalRing`, `PaperLib.NobusawaGammaRing.ofRing`,
   `PaperLib.GammaRing.ofAlgebra`, `PaperLib.GammaRing.ofNonUnitalAlgebra`), rectangular separation
   on `Matrix (Fin 2) (Fin 3) ℚ`, and Barnes vs Nobusawa separation on `(ℤ × ℤ, ℤ)`.

## Main definitions

- `PaperLib.GammaRing`, `PaperLib.NobusawaGammaRing`: Barnes and Nobusawa $\Gamma$-ring
  typeclasses.
- `PaperLib.GammaRing.gmulAddHom`: bundled tri-additive homomorphism
  $M \to_+ \Gamma \to_+ M \to_+ M$.
- `PaperLib.NobusawaGammaRing.dualGammaRing`: Nobusawa's dual Barnes $\Gamma$-ring structure on
  $(\Gamma, M)$.
- `PaperLib.GammaRing.gmulChain`, `PaperLib.GammaRing.gmulSeq`: iterated alternating
  $\Gamma$-products.
- `PaperLib.GammaRing.IsGammaUnity`, `PaperLib.GammaRing.IsGammaIdempotent`,
  `PaperLib.GammaRing.IsNontrivialGammaIdempotent`: $\gamma$-unities, $\gamma$-idempotents, and
  nontrivial $\gamma$-idempotents.
- `PaperLib.Matrix.instGammaRing`, `PaperLib.Matrix.instNobusawaGammaRing`,
  `PaperLib.LinearMap.instGammaRing`, `PaperLib.Prod.instGammaRing`,
  `PaperLib.Prod.instNobusawaGammaRing`, `PaperLib.GammaRing.ofNonUnitalRing`,
  `PaperLib.NobusawaGammaRing.ofRing`, `PaperLib.GammaRing.ofAlgebra`,
  `PaperLib.GammaRing.ofNonUnitalAlgebra`: canonical $\Gamma$-ring structures on matrices, linear
  maps, products, rings, and algebras.

## Main results

- `PaperLib.NobusawaGammaRing.gmulDual_add_left`, `PaperLib.NobusawaGammaRing.gmulDual_assoc`:
  automatic tri-additivity and associativity of the dual product in Nobusawa $\Gamma$-rings.
- `PaperLib.GammaRing.gmulChain_snoc`, `PaperLib.GammaRing.gmulChain_cons`,
  `PaperLib.GammaRing.gmulChain_update_add`: recursion and coordinatewise additivity of iterated
  $\Gamma$-products.
- `PaperLib.GammaRing.IsGammaUnity.eq_of_isGammaUnity`,
  `PaperLib.GammaRing.isNontrivialGammaIdempotent_iff_ne_of_isGammaUnity`: uniqueness of
  $\gamma$-unities and characterization of nontrivial $\gamma$-idempotents.
- `PaperLib.Matrix.not_isGammaUnity_of_card_ne`,
  `PaperLib.Matrix.not_isGammaUnity_fin_two_three_rat`,
  `PaperLib.Matrix.exists_isNontrivialGammaIdempotent_fin_two_three_rat`,
  `PaperLib.GammaRing.not_exists_gmulDual_prod_int_algebra`: rectangular matrix and Barnes vs
  Nobusawa separation results.

## References

- N. Nobusawa, *On a generalization of the ring theory*, Osaka J. Math. **1** (1964), 81–89,
  DOI `10.18910/12354`.
- W. E. Barnes, *On the $\Gamma$-rings of Nobusawa*, Pacific J. Math. **18** (1966), 411–422,
  DOI `10.2140/pjm.1966.18.411`.
- J. Luh, *On the theory of simple $\Gamma$-rings*, Michigan Math. J. **16** (1969), 65–75,
  DOI `10.1307/mmj/1029000167`.
-/

public section

universe u v

namespace PaperLib

/-! ### 1. Barnes and Nobusawa $\Gamma$-rings -/

/-- A $\Gamma$-ring in the sense of Barnes (1966) on additive commutative groups $M$ and $\Gamma$
consists of a ternary product $\mathrm{gmul} : M \to \Gamma \to M \to M$, written
$(x, \alpha, y) \mapsto x\alpha y$, that is additive in each argument and satisfies the mixed
associative law $(x\alpha y)\beta z = x\alpha(y\beta z)$. -/
class GammaRing (M : Type u) (Γ : Type v) [AddCommGroup M] [AddCommGroup Γ] where
  /-- The ternary $\Gamma$-multiplication $M \to \Gamma \to M \to M$. -/
  gmul : M → Γ → M → M
  /-- Left additivity: $(x + y)\alpha z = x\alpha z + y\alpha z$. -/
  gmul_add_left (x y : M) (α : Γ) (z : M) : gmul (x + y) α z = gmul x α z + gmul y α z
  /-- Middle additivity in the $\Gamma$-slot: $x(\alpha + \beta)y = x\alpha y + x\beta y$. -/
  gmul_add_mid (x : M) (α β : Γ) (y : M) : gmul x (α + β) y = gmul x α y + gmul x β y
  /-- Right additivity: $x\alpha(y + z) = x\alpha y + x\alpha z$. -/
  gmul_add_right (x : M) (α : Γ) (y z : M) : gmul x α (y + z) = gmul x α y + gmul x α z
  /-- Ternary associativity: $(x\alpha y)\beta z = x\alpha(y\beta z)$. -/
  gmul_assoc (x y z : M) (α β : Γ) : gmul (gmul x α y) β z = gmul x α (gmul y β z)

/-- A $\Gamma$-ring in the sense of Nobusawa (1964) is a Barnes $\Gamma$-ring equipped with a dual
ternary product $\mathrm{gmulDual} : \Gamma \to M \to \Gamma \to \Gamma$ satisfying
$(x\alpha y)\beta z = x(\alpha y \beta)z$ and faithfulness of $\Gamma$ on $M$. -/
class NobusawaGammaRing (M : Type u) (Γ : Type v) [AddCommGroup M] [AddCommGroup Γ]
    extends GammaRing M Γ where
  /-- The dual ternary $\Gamma$-multiplication $\Gamma \to M \to \Gamma \to \Gamma$. -/
  gmulDual : Γ → M → Γ → Γ
  /-- Mixed associativity relating $\mathrm{gmul}$ and $\mathrm{gmulDual}$:
  $(x\alpha y)\beta z = x(\alpha y \beta)z$. -/
  gmul_assoc_dual (x y z : M) (α β : Γ) : gmul (gmul x α y) β z = gmul x (gmulDual α y β) z
  /-- Faithfulness on $M$: if $x\gamma y = 0$ for all $x, y \in M$, then $\gamma = 0$. -/
  eq_zero_of_forall_gmul_eq_zero {γ : Γ} : (∀ x y : M, gmul x γ y = 0) → γ = 0

/-! ### 2. Multi-additive algebraic laws -/

namespace GammaRing

section AlgebraicLaws

variable {M : Type u} {Γ : Type v} [AddCommGroup M] [AddCommGroup Γ] [GammaRing M Γ]

attribute [simp, grind =] gmul_add_left gmul_add_mid gmul_add_right

/-- Zero absorption in the left $M$-slot: $0\alpha y = 0$. -/
@[simp, grind =] theorem zero_gmul (α : Γ) (y : M) : gmul 0 α y = 0 := by
  have h := gmul_add_left (0 : M) 0 α y; rw [zero_add] at h; exact left_eq_add.mp h

/-- Zero absorption in the middle $\Gamma$-slot: $x 0 y = 0$. -/
@[simp, grind =] theorem gmul_zero_mid (x : M) (y : M) : gmul x (0 : Γ) y = 0 := by
  have h := gmul_add_mid x (0 : Γ) 0 y; rw [zero_add] at h; exact left_eq_add.mp h

/-- Zero absorption in the right $M$-slot: $x\alpha 0 = 0$. -/
@[simp, grind =] theorem gmul_zero_right (x : M) (α : Γ) : gmul x α 0 = 0 := by
  have h := gmul_add_right x α 0 0; rw [zero_add] at h; exact left_eq_add.mp h

/-- Ternary $\Gamma$-multiplication bundled as a tri-additive homomorphism
$M \to_+ \Gamma \to_+ M \to_+ M$. -/
def gmulAddHom : M →+ Γ →+ M →+ M where
  toFun x :=
    { toFun := fun α ↦
        { toFun := fun y ↦ gmul x α y, map_zero' := gmul_zero_right x α,
          map_add' := gmul_add_right x α }
      map_zero' := by ext y; exact gmul_zero_mid x y
      map_add' := fun α β ↦ by ext y; exact gmul_add_mid x α β y }
  map_zero' := by ext α y; exact zero_gmul α y
  map_add' x₁ x₂ := by ext α y; exact gmul_add_left x₁ x₂ α y

/-- Bundled-homomorphism unfolding of `GammaRing.gmulAddHom`. -/
theorem gmulAddHom_def :
    gmulAddHom (M := M) (Γ := Γ) =
      { toFun := fun x ↦
          { toFun := fun α ↦
              { toFun := fun y ↦ gmul x α y, map_zero' := gmul_zero_right x α,
                map_add' := gmul_add_right x α }
            map_zero' := by ext y; exact gmul_zero_mid x y
            map_add' := fun α β ↦ by ext y; exact gmul_add_mid x α β y }
        map_zero' := by ext α y; exact zero_gmul α y
        map_add' := fun x₁ x₂ ↦ by ext α y; exact gmul_add_left x₁ x₂ α y } := by rfl

/-- Applying `GammaRing.gmulAddHom` to `(x, α, y)` evaluates to `GammaRing.gmul x α y`. -/
@[simp, grind =] theorem gmulAddHom_apply (x : M) (α : Γ) (y : M) :
    gmulAddHom x α y = gmul x α y := by rfl

/-- Negation commutes with $\Gamma$-multiplication in the left $M$-slot. -/
@[simp, grind =] theorem neg_gmul (x : M) (α : Γ) (y : M) : gmul (-x) α y = -gmul x α y :=
  (((gmulAddHom (M := M) (Γ := Γ)).flip α).flip y).map_neg x

/-- Negation commutes with $\Gamma$-multiplication in the middle $\Gamma$-slot. -/
@[simp, grind =] theorem gmul_neg_mid (x : M) (α : Γ) (y : M) : gmul x (-α) y = -gmul x α y :=
  ((gmulAddHom x).flip y).map_neg α

/-- Negation commutes with $\Gamma$-multiplication in the right $M$-slot. -/
@[simp, grind =] theorem gmul_neg_right (x : M) (α : Γ) (y : M) : gmul x α (-y) = -gmul x α y :=
  (gmulAddHom x α).map_neg y

/-- Subtraction distributes over $\Gamma$-multiplication in the left $M$-slot. -/
@[simp, grind =] theorem sub_gmul (x₁ x₂ : M) (α : Γ) (y : M) :
    gmul (x₁ - x₂) α y = gmul x₁ α y - gmul x₂ α y :=
  (((gmulAddHom (M := M) (Γ := Γ)).flip α).flip y).map_sub x₁ x₂

/-- Subtraction distributes over $\Gamma$-multiplication in the middle $\Gamma$-slot. -/
@[simp, grind =] theorem gmul_sub_mid (x : M) (α₁ α₂ : Γ) (y : M) :
    gmul x (α₁ - α₂) y = gmul x α₁ y - gmul x α₂ y :=
  ((gmulAddHom x).flip y).map_sub α₁ α₂

/-- Subtraction distributes over $\Gamma$-multiplication in the right $M$-slot. -/
@[simp, grind =] theorem gmul_sub_right (x : M) (α : Γ) (y₁ y₂ : M) :
    gmul x α (y₁ - y₂) = gmul x α y₁ - gmul x α y₂ :=
  (gmulAddHom x α).map_sub y₁ y₂

/-- Natural-number scalar multiples commute with $\Gamma$-multiplication in the left $M$-slot. -/
@[simp, grind =] theorem nsmul_gmul (n : ℕ) (x : M) (α : Γ) (y : M) :
    gmul (n • x) α y = n • gmul x α y :=
  (((gmulAddHom (M := M) (Γ := Γ)).flip α).flip y).map_nsmul n x

/-- Natural-number scalar multiples commute with $\Gamma$-multiplication in the $\Gamma$-slot. -/
@[simp, grind =] theorem gmul_nsmul_mid (x : M) (n : ℕ) (α : Γ) (y : M) :
    gmul x (n • α) y = n • gmul x α y :=
  ((gmulAddHom x).flip y).map_nsmul n α

/-- Natural-number scalar multiples commute with $\Gamma$-multiplication in the right $M$-slot. -/
@[simp, grind =] theorem gmul_nsmul_right (x : M) (α : Γ) (n : ℕ) (y : M) :
    gmul x α (n • y) = n • gmul x α y :=
  (gmulAddHom x α).map_nsmul n y

/-- Integer scalar multiples commute with $\Gamma$-multiplication in the left $M$-slot. -/
@[simp, grind =] theorem zsmul_gmul (n : ℤ) (x : M) (α : Γ) (y : M) :
    gmul (n • x) α y = n • gmul x α y :=
  (((gmulAddHom (M := M) (Γ := Γ)).flip α).flip y).map_zsmul n x

/-- Integer scalar multiples commute with $\Gamma$-multiplication in the middle $\Gamma$-slot. -/
@[simp, grind =] theorem gmul_zsmul_mid (x : M) (n : ℤ) (α : Γ) (y : M) :
    gmul x (n • α) y = n • gmul x α y :=
  ((gmulAddHom x).flip y).map_zsmul n α

/-- Integer scalar multiples commute with $\Gamma$-multiplication in the right $M$-slot. -/
@[simp, grind =] theorem gmul_zsmul_right (x : M) (α : Γ) (n : ℤ) (y : M) :
    gmul x α (n • y) = n • gmul x α y :=
  (gmulAddHom x α).map_zsmul n y

/-- Finite sums distribute over $\Gamma$-multiplication in the left $M$-slot. -/
@[simp, grind =] theorem sum_gmul {ι : Type*} (s : Finset ι) (f : ι → M) (α : Γ) (y : M) :
    gmul (∑ i ∈ s, f i) α y = ∑ i ∈ s, gmul (f i) α y :=
  map_sum (((gmulAddHom (M := M) (Γ := Γ)).flip α).flip y) f s

/-- Finite sums distribute over $\Gamma$-multiplication in the middle $\Gamma$-slot. -/
@[simp, grind =] theorem gmul_sum_mid {ι : Type*} (x : M) (s : Finset ι) (f : ι → Γ) (y : M) :
    gmul x (∑ i ∈ s, f i) y = ∑ i ∈ s, gmul x (f i) y :=
  map_sum ((gmulAddHom x).flip y) f s

/-- Finite sums distribute over $\Gamma$-multiplication in the right $M$-slot. -/
@[simp, grind =] theorem gmul_sum_right {ι : Type*} (x : M) (α : Γ) (s : Finset ι) (f : ι → M) :
    gmul x α (∑ i ∈ s, f i) = ∑ i ∈ s, gmul x α (f i) :=
  map_sum (gmulAddHom x α) f s

end AlgebraicLaws

end GammaRing

/-! ### 3. Nobusawa's duality theorem -/

namespace NobusawaGammaRing

section DualGammaRing

variable {M : Type u} {Γ : Type v} [AddCommGroup M] [AddCommGroup Γ] [NobusawaGammaRing M Γ]

/-- Extensionality of $\Gamma$-elements by their action on $M$ in a Nobusawa $\Gamma$-ring: if
$x\alpha y = x\beta y$ for all $x, y \in M$, then $\alpha = \beta$. -/
theorem eq_of_forall_gmul_eq {α β : Γ}
    (h : ∀ x y : M, GammaRing.gmul x α y = GammaRing.gmul x β y) : α = β := by
  refine sub_eq_zero.mp (eq_zero_of_forall_gmul_eq_zero (M := M) fun x y ↦ ?_)
  rw [GammaRing.gmul_sub_mid, sub_eq_zero]; exact h x y

/-- Right-associated form of dual associativity: $x\alpha(y\beta z) = x(\alpha y \beta)z$. -/
theorem gmul_assoc_dual_right (x y z : M) (α β : Γ) :
    GammaRing.gmul x α (GammaRing.gmul y β z) = GammaRing.gmul x (gmulDual α y β) z := by
  rw [← GammaRing.gmul_assoc, gmul_assoc_dual]

/-- Left additivity of the dual product:
$(\alpha_1 + \alpha_2)x\beta = \alpha_1 x \beta + \alpha_2 x \beta$. -/
@[simp, grind =] theorem gmulDual_add_left (α₁ α₂ : Γ) (x : M) (β : Γ) :
    gmulDual (α₁ + α₂) x β = gmulDual α₁ x β + gmulDual α₂ x β := by
  refine eq_of_forall_gmul_eq (M := M) fun u v ↦ ?_
  rw [← gmul_assoc_dual, GammaRing.gmul_add_mid, GammaRing.gmul_add_left, gmul_assoc_dual,
    gmul_assoc_dual, ← GammaRing.gmul_add_mid]

/-- Middle additivity of the dual product:
$\alpha(x_1 + x_2)\beta = \alpha x_1 \beta + \alpha x_2 \beta$. -/
@[simp, grind =] theorem gmulDual_add_mid (α : Γ) (x₁ x₂ : M) (β : Γ) :
    gmulDual α (x₁ + x₂) β = gmulDual α x₁ β + gmulDual α x₂ β := by
  refine eq_of_forall_gmul_eq (M := M) fun u v ↦ ?_
  rw [← gmul_assoc_dual, GammaRing.gmul_add_right, GammaRing.gmul_add_left, gmul_assoc_dual,
    gmul_assoc_dual, ← GammaRing.gmul_add_mid]

/-- Right additivity of the dual product:
$\alpha x(\beta_1 + \beta_2) = \alpha x \beta_1 + \alpha x \beta_2$. -/
@[simp, grind =] theorem gmulDual_add_right (α : Γ) (x : M) (β₁ β₂ : Γ) :
    gmulDual α x (β₁ + β₂) = gmulDual α x β₁ + gmulDual α x β₂ := by
  refine eq_of_forall_gmul_eq (M := M) fun u v ↦ ?_
  rw [← gmul_assoc_dual, GammaRing.gmul_add_mid, gmul_assoc_dual, gmul_assoc_dual,
    ← GammaRing.gmul_add_mid]

/-- Ternary associativity of `gmulDual`: $(\alpha x \beta) y \gamma = \alpha x (\beta y \gamma)$. -/
theorem gmulDual_assoc (α β γ : Γ) (x y : M) :
    gmulDual (gmulDual α x β) y γ = gmulDual α x (gmulDual β y γ) := by
  refine eq_of_forall_gmul_eq (M := M) fun u v ↦ ?_
  calc
    GammaRing.gmul u (gmulDual (gmulDual α x β) y γ) v
      = GammaRing.gmul (GammaRing.gmul (GammaRing.gmul u α x) β y) γ v := by
        rw [← gmul_assoc_dual, ← gmul_assoc_dual]
    _ = GammaRing.gmul u α (GammaRing.gmul (GammaRing.gmul x β y) γ v) := by
        rw [GammaRing.gmul_assoc u, GammaRing.gmul_assoc u]
    _ = GammaRing.gmul u α (GammaRing.gmul x (gmulDual β y γ) v) := by rw [gmul_assoc_dual]
    _ = GammaRing.gmul u (gmulDual α x (gmulDual β y γ)) v := by
        rw [← GammaRing.gmul_assoc, gmul_assoc_dual]

/-- Nobusawa's duality theorem: in any Nobusawa $\Gamma$-ring $(M, \Gamma)$, the parameter group
$\Gamma$ is canonically a Barnes $\Gamma$-ring over $M$ under `NobusawaGammaRing.gmulDual`.
Defined as a `def` rather than a global instance to avoid cyclic typeclass loops. -/
@[expose, instance_reducible]
def dualGammaRing : GammaRing Γ M where
  gmul := gmulDual
  gmul_add_left := gmulDual_add_left
  gmul_add_mid := gmulDual_add_mid
  gmul_add_right := gmulDual_add_right
  gmul_assoc := gmulDual_assoc

/-- Evaluation of ternary multiplication in `NobusawaGammaRing.dualGammaRing`. -/
@[simp, grind =] theorem dualGammaRing_gmul (α : Γ) (x : M) (β : Γ) :
    @GammaRing.gmul Γ M _ _ dualGammaRing α x β = gmulDual α x β := rfl

/-- Zero absorption in the left $\Gamma$-slot of `NobusawaGammaRing.gmulDual`. -/
@[simp, grind =] theorem zero_gmulDual (x : M) (β : Γ) : gmulDual (0 : Γ) x β = 0 :=
  @GammaRing.zero_gmul Γ M _ _ dualGammaRing x β

/-- Zero absorption in the middle $M$-slot of `NobusawaGammaRing.gmulDual`. -/
@[simp, grind =] theorem gmulDual_zero_mid (α β : Γ) : gmulDual α (0 : M) β = 0 :=
  @GammaRing.gmul_zero_mid Γ M _ _ dualGammaRing α β

/-- Zero absorption in the right $\Gamma$-slot of `NobusawaGammaRing.gmulDual`. -/
@[simp, grind =] theorem gmulDual_zero_right (α : Γ) (x : M) : gmulDual α x 0 = 0 :=
  @GammaRing.gmul_zero_right Γ M _ _ dualGammaRing α x

end DualGammaRing

end NobusawaGammaRing

/-! ### 4. Iterated alternating $\Gamma$-products -/

namespace GammaRing

section TupleHelpers

private lemma init_cons_nondep {α : Type*} {m : ℕ} (u : α) (x : Fin (m + 1) → α) :
    Fin.init (Fin.cons u x : Fin (m + 2) → α) = (Fin.cons u (Fin.init x) : Fin (m + 1) → α) := by
  ext i; exact Fin.cases rfl (fun _ ↦ rfl) i

private lemma init_update_last {α : Type*} {m : ℕ} (x : Fin (m + 2) → α) (a : α) :
    Fin.init (Function.update x (Fin.last (m + 1)) a) = Fin.init x := by
  ext j; exact Function.update_of_ne (Fin.castSucc_ne_last j) a x

private lemma init_update_castSucc {α : Type*} {m : ℕ} (x : Fin (m + 2) → α) (j : Fin (m + 1))
    (a : α) : Fin.init (Function.update x j.castSucc a) = Function.update (Fin.init x) j a := by
  ext k; by_cases h : k = j
  · subst h; simp [Fin.init]
  · simp [Fin.init, h, Fin.castSucc_inj.not.mpr h]

end TupleHelpers

section IteratedProducts

variable {M : Type u} {Γ : Type v} [AddCommGroup M] [AddCommGroup Γ] [GammaRing M Γ]

/-- Left-associated iterated alternating $\Gamma$-product $x_0 \gamma_0 x_1 \cdots \gamma_{m-1} x_m$
of $m + 1$ elements of $M$ and $m$ elements of $\Gamma$. -/
def gmulChain : ∀ (m : ℕ), (Fin (m + 1) → M) → (Fin m → Γ) → M
  | 0, x, _ => x 0
  | m + 1, x, γ =>
      gmul (gmulChain m (Fin.init x) (Fin.init γ)) (γ (Fin.last m)) (x (Fin.last (m + 1)))

/-- General-length iterated alternating $\Gamma$-product of $n$ elements of $M$ and $n - 1$
elements of $\Gamma$, returning $0$ at $n = 0$ and `GammaRing.gmulChain` at $n = m + 1$. -/
def gmulSeq : ∀ (n : ℕ), (Fin n → M) → (Fin (n - 1) → Γ) → M
  | 0, _, _ => 0
  | m + 1, x, γ => gmulChain m x γ

/-- Base case of `GammaRing.gmulChain` for a single element of $M$. -/
@[simp, grind =] theorem gmulChain_zero (x : Fin 1 → M) (γ : Fin 0 → Γ) : gmulChain 0 x γ = x 0 :=
  by rfl

/-- Recursive unfolding of `GammaRing.gmulChain` at $m + 1$ via `Fin.init` and `Fin.last`. -/
theorem gmulChain_succ {m : ℕ} (x : Fin (m + 2) → M) (γ : Fin (m + 1) → Γ) :
    gmulChain (m + 1) x γ =
      gmul (gmulChain m (Fin.init x) (Fin.init γ)) (γ (Fin.last m)) (x (Fin.last (m + 1))) := by
  rfl

/-- Empty-tuple value of `GammaRing.gmulSeq` at $n = 0$. -/
@[simp, grind =] theorem gmulSeq_zero (x : Fin 0 → M) (γ : Fin 0 → Γ) :
    gmulSeq 0 x γ = 0 := by rfl

/-- Successor reduction of `GammaRing.gmulSeq` at $m + 1$ to `GammaRing.gmulChain`. -/
@[simp, grind =] theorem gmulSeq_succ {m : ℕ} (x : Fin (m + 1) → M) (γ : Fin m → Γ) :
    gmulSeq (m + 1) x γ = gmulChain m x γ := by rfl

/-- Binary-step evaluation of `GammaRing.gmulChain` at $m = 1$. -/
theorem gmulChain_one (x : Fin 2 → M) (γ : Fin 1 → Γ) :
    gmulChain 1 x γ = gmul (x 0) (γ 0) (x 1) := by rfl

/-- Singleton evaluation of `GammaRing.gmulSeq` at $n = 1$. -/
theorem gmulSeq_one (x : Fin 1 → M) (γ : Fin 0 → Γ) : gmulSeq 1 x γ = x 0 := by rfl

/-- Ternary evaluation of `GammaRing.gmulSeq` at $n = 2$. -/
theorem gmulSeq_two (x : Fin 2 → M) (γ : Fin 1 → Γ) :
    gmulSeq 2 x γ = gmul (x 0) (γ 0) (x 1) := by rfl

/-- Appending a final $\Gamma$-parameter $\beta$ and $M$-factor $u$ via `Fin.snoc` multiplies on
the right of `GammaRing.gmulChain`. -/
@[simp, grind =] theorem gmulChain_snoc {m : ℕ} (x : Fin (m + 1) → M) (u : M) (γ : Fin m → Γ)
    (β : Γ) : gmulChain (m + 1) (Fin.snoc x u) (Fin.snoc γ β) = gmul (gmulChain m x γ) β u := by
  rw [gmulChain_succ, Fin.init_snoc, Fin.init_snoc, Fin.snoc_last, Fin.snoc_last]

/-- Prepending an initial $M$-factor $u$ and $\Gamma$-parameter $\beta$ via `Fin.cons` multiplies
on the left of `GammaRing.gmulChain` by ternary associativity. -/
@[simp, grind =] theorem gmulChain_cons {m : ℕ} (u : M) (x : Fin (m + 1) → M) (β : Γ)
    (γ : Fin m → Γ) :
    gmulChain (m + 1) (Fin.cons u x) (Fin.cons β γ) = gmul u β (gmulChain m x γ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [gmulChain_succ, init_cons_nondep, init_cons_nondep]
    have hlast_x : (Fin.cons u x : Fin (m + 3) → M) (Fin.last (m + 2)) = x (Fin.last (m + 1)) := rfl
    have hlast_γ : (Fin.cons β γ : Fin (m + 2) → Γ) (Fin.last (m + 1)) = γ (Fin.last m) := rfl
    rw [hlast_x, hlast_γ, ih, gmul_assoc, ← gmulChain_succ]

/-- If any $M$-entry $x_i$ vanishes, `GammaRing.gmulChain` vanishes. -/
theorem gmulChain_eq_zero_of_eq_zero {m : ℕ} {x : Fin (m + 1) → M} (γ : Fin m → Γ)
    {i : Fin (m + 1)} (hi : x i = 0) : gmulChain m x γ = 0 := by
  induction m with
  | zero => rw [gmulChain_zero, ← Fin.eq_zero i]; exact hi
  | succ m ih =>
    rw [gmulChain_succ]; refine Fin.lastCases ?_ ?_ i hi
    · intro hlast; rw [hlast, gmul_zero_right]
    · intro j hj; rw [ih (Fin.init γ) (i := j) hj, zero_gmul]

/-- If any $M$-entry $x_i$ vanishes, `GammaRing.gmulSeq` vanishes. -/
theorem gmulSeq_eq_zero_of_eq_zero {n : ℕ} {x : Fin n → M} (γ : Fin (n - 1) → Γ)
    {i : Fin n} (hi : x i = 0) : gmulSeq n x γ = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m => exact gmulChain_eq_zero_of_eq_zero γ hi

/-- If any $\Gamma$-entry $\gamma_j$ vanishes, `GammaRing.gmulChain` vanishes. -/
theorem gmulChain_eq_zero_of_gamma_eq_zero {m : ℕ} (x : Fin (m + 1) → M) {γ : Fin m → Γ}
    {j : Fin m} (hj : γ j = 0) : gmulChain m x γ = 0 := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [gmulChain_succ]; refine Fin.lastCases ?_ ?_ j hj
    · intro hlast; rw [hlast, gmul_zero_mid]
    · intro k hk; rw [ih (Fin.init x) (j := k) hk, zero_gmul]

/-- If any $\Gamma$-entry $\gamma_j$ vanishes, `GammaRing.gmulSeq` vanishes. -/
theorem gmulSeq_eq_zero_of_gamma_eq_zero {n : ℕ} (x : Fin n → M) {γ : Fin (n - 1) → Γ}
    {j : Fin (n - 1)} (hj : γ j = 0) : gmulSeq n x γ = 0 := by
  cases n with
  | zero => rfl
  | succ m => exact gmulChain_eq_zero_of_gamma_eq_zero x hj

/-- Coordinatewise additivity of `GammaRing.gmulChain` under `Function.update` in any $M$-slot. -/
theorem gmulChain_update_add {m : ℕ} (x : Fin (m + 1) → M) (γ : Fin m → Γ) (i : Fin (m + 1))
    (a b : M) :
    gmulChain m (Function.update x i (a + b)) γ =
      gmulChain m (Function.update x i a) γ + gmulChain m (Function.update x i b) γ := by
  induction m with
  | zero => rw [Fin.eq_zero i]; simp
  | succ m ih =>
    refine Fin.lastCases ?_ ?_ i
    · simp only [gmulChain_succ, init_update_last, Function.update_self, gmul_add_right]
    · intro j
      simp only [gmulChain_succ, init_update_castSucc,
        Function.update_of_ne (Fin.castSucc_ne_last j).symm, ih, gmul_add_left]

/-- Coordinatewise additivity of `GammaRing.gmulSeq` under `Function.update` in any $M$-slot. -/
theorem gmulSeq_update_add {n : ℕ} (x : Fin n → M) (γ : Fin (n - 1) → Γ) (i : Fin n) (a b : M) :
    gmulSeq n (Function.update x i (a + b)) γ =
      gmulSeq n (Function.update x i a) γ + gmulSeq n (Function.update x i b) γ := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m => exact gmulChain_update_add x γ i a b

/-- Updating any $M$-slot of `GammaRing.gmulChain` to $0$ yields $0$. -/
@[simp, grind =] theorem gmulChain_update_zero {m : ℕ} (x : Fin (m + 1) → M) (γ : Fin m → Γ)
    (i : Fin (m + 1)) : gmulChain m (Function.update x i 0) γ = 0 :=
  gmulChain_eq_zero_of_eq_zero γ (Function.update_self i 0 x)

/-- Updating any $M$-slot of `GammaRing.gmulSeq` to $0$ yields $0$. -/
@[simp, grind =] theorem gmulSeq_update_zero {n : ℕ} (x : Fin n → M) (γ : Fin (n - 1) → Γ)
    (i : Fin n) : gmulSeq n (Function.update x i 0) γ = 0 := by
  cases n with | zero => rfl | succ m => exact gmulChain_update_zero x γ i

/-- Coordinatewise negation of `GammaRing.gmulChain` under `Function.update` in any $M$-slot. -/
@[simp, grind =] theorem gmulChain_update_neg {m : ℕ} (x : Fin (m + 1) → M) (γ : Fin m → Γ)
    (i : Fin (m + 1)) (a : M) :
    gmulChain m (Function.update x i (-a)) γ = -gmulChain m (Function.update x i a) γ := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← gmulChain_update_add, neg_add_cancel, gmulChain_update_zero]

/-- Coordinatewise negation of `GammaRing.gmulSeq` under `Function.update` in any $M$-slot. -/
@[simp, grind =] theorem gmulSeq_update_neg {n : ℕ} (x : Fin n → M) (γ : Fin (n - 1) → Γ)
    (i : Fin n) (a : M) :
    gmulSeq n (Function.update x i (-a)) γ = -gmulSeq n (Function.update x i a) γ := by
  cases n with | zero => exact Fin.elim0 i | succ m => exact gmulChain_update_neg x γ i a

/-- Coordinatewise subtraction of `GammaRing.gmulChain` under `Function.update` in any $M$-slot. -/
theorem gmulChain_update_sub {m : ℕ} (x : Fin (m + 1) → M) (γ : Fin m → Γ) (i : Fin (m + 1))
    (a b : M) :
    gmulChain m (Function.update x i (a - b)) γ =
      gmulChain m (Function.update x i a) γ - gmulChain m (Function.update x i b) γ := by
  rw [sub_eq_add_neg, gmulChain_update_add, gmulChain_update_neg, ← sub_eq_add_neg]

/-- Coordinatewise subtraction of `GammaRing.gmulSeq` under `Function.update` in any $M$-slot. -/
theorem gmulSeq_update_sub {n : ℕ} (x : Fin n → M) (γ : Fin (n - 1) → Γ) (i : Fin n) (a b : M) :
    gmulSeq n (Function.update x i (a - b)) γ =
      gmulSeq n (Function.update x i a) γ - gmulSeq n (Function.update x i b) γ := by
  cases n with | zero => exact Fin.elim0 i | succ m => exact gmulChain_update_sub x γ i a b

/-- Additivity in the head entry of `Fin.cons` for `GammaRing.gmulChain`. -/
theorem gmulChain_cons_add {m : ℕ} (u v : M) (x : Fin m → M) (γ : Fin m → Γ) :
    gmulChain m (Fin.cons (u + v) x) γ =
      gmulChain m (Fin.cons u x) γ + gmulChain m (Fin.cons v x) γ := by
  simpa only [Fin.update_cons_zero] using gmulChain_update_add (Fin.cons u x) γ 0 u v

/-- Subtraction in the head entry of `Fin.cons` for `GammaRing.gmulChain`. -/
theorem gmulChain_cons_sub {m : ℕ} (u v : M) (x : Fin m → M) (γ : Fin m → Γ) :
    gmulChain m (Fin.cons (u - v) x) γ =
      gmulChain m (Fin.cons u x) γ - gmulChain m (Fin.cons v x) γ := by
  simpa only [Fin.update_cons_zero] using gmulChain_update_sub (Fin.cons u x) γ 0 u v

/-- Additivity in the final entry of `Fin.snoc` for `GammaRing.gmulChain`. -/
theorem gmulChain_snoc_add {m : ℕ} (x : Fin m → M) (u v : M) (γ : Fin m → Γ) :
    gmulChain m (Fin.snoc x (u + v)) γ =
      gmulChain m (Fin.snoc x u) γ + gmulChain m (Fin.snoc x v) γ := by
  simpa only [Fin.update_snoc_last] using gmulChain_update_add (Fin.snoc x u) γ (Fin.last m) u v

/-- Subtraction in the final entry of `Fin.snoc` for `GammaRing.gmulChain`. -/
theorem gmulChain_snoc_sub {m : ℕ} (x : Fin m → M) (u v : M) (γ : Fin m → Γ) :
    gmulChain m (Fin.snoc x (u - v)) γ =
      gmulChain m (Fin.snoc x u) γ - gmulChain m (Fin.snoc x v) γ := by
  simpa only [Fin.update_snoc_last] using gmulChain_update_sub (Fin.snoc x u) γ (Fin.last m) u v

end IteratedProducts

/-! ### 5. $\gamma$-Unities and $\gamma$-idempotents -/

section UnitiesAndIdempotents

variable {M : Type u} {Γ : Type v} [AddCommGroup M] [AddCommGroup Γ] [GammaRing M Γ]

/-- An element $u \in M$ is a $\gamma$-unity (for $\gamma \in \Gamma$) if $u \neq 0$ and
$u\gamma x = x = x\gamma u$ for every $x \in M$. -/
def IsGammaUnity (γ : Γ) (u : M) : Prop :=
  u ≠ 0 ∧ ∀ x : M, gmul u γ x = x ∧ gmul x γ u = x

/-- Definitional unfolding of `GammaRing.IsGammaUnity`. -/
theorem isGammaUnity_def (γ : Γ) (u : M) :
    IsGammaUnity γ u = (u ≠ 0 ∧ ∀ x : M, gmul u γ x = x ∧ gmul x γ u = x) := by rfl

/-- Logical characterization of `GammaRing.IsGammaUnity`. -/
@[grind =] theorem isGammaUnity_iff {γ : Γ} {u : M} :
    IsGammaUnity γ u ↔ u ≠ 0 ∧ ∀ x : M, gmul u γ x = x ∧ gmul x γ u = x := Iff.rfl

/-- A $\gamma$-unity is nonzero. -/
theorem IsGammaUnity.ne_zero {γ : Γ} {u : M} (hu : IsGammaUnity γ u) : u ≠ 0 := hu.1

/-- Left multiplication by a $\gamma$-unity via $\gamma$ is the identity on $M$. -/
theorem IsGammaUnity.gmul_left {γ : Γ} {u : M} (hu : IsGammaUnity γ u) (x : M) :
    gmul u γ x = x := (hu.2 x).1

/-- Right multiplication by a $\gamma$-unity via $\gamma$ is the identity on $M$. -/
theorem IsGammaUnity.gmul_right {γ : Γ} {u : M} (hu : IsGammaUnity γ u) (x : M) :
    gmul x γ u = x := (hu.2 x).2

/-- The parameter $\gamma$ of any $\gamma$-unity is nonzero. -/
theorem IsGammaUnity.gamma_ne_zero {γ : Γ} {u : M} (hu : IsGammaUnity γ u) : γ ≠ 0 := by
  intro hγ; apply hu.ne_zero
  have h := hu.gmul_left u; rw [hγ, gmul_zero_mid] at h; exact h.symm

/-- Zero is never a $\gamma$-unity. -/
theorem not_isGammaUnity_zero (γ : Γ) : ¬ IsGammaUnity γ (0 : M) := fun h ↦ h.ne_zero rfl

/-- For a fixed parameter $\gamma \in \Gamma$, a $\gamma$-unity in $M$ is unique when it exists. -/
theorem IsGammaUnity.eq_of_isGammaUnity {γ : Γ} {u v : M} (hu : IsGammaUnity γ u)
    (hv : IsGammaUnity γ v) : u = v :=
  (hv.gmul_right u).symm.trans (hu.gmul_left v)

/-- An element $e \in M$ is a $\gamma$-idempotent (for $\gamma \in \Gamma$) if $e \neq 0$ and
$e\gamma e = e$. -/
def IsGammaIdempotent (γ : Γ) (e : M) : Prop :=
  e ≠ 0 ∧ gmul e γ e = e

/-- Definitional unfolding of `GammaRing.IsGammaIdempotent`. -/
theorem isGammaIdempotent_def (γ : Γ) (e : M) :
    IsGammaIdempotent γ e = (e ≠ 0 ∧ gmul e γ e = e) := by rfl

/-- Logical characterization of `GammaRing.IsGammaIdempotent`. -/
@[simp, grind =] theorem isGammaIdempotent_iff {γ : Γ} {e : M} :
    IsGammaIdempotent γ e ↔ e ≠ 0 ∧ gmul e γ e = e := Iff.rfl

/-- A $\gamma$-idempotent is nonzero. -/
theorem IsGammaIdempotent.ne_zero {γ : Γ} {e : M} (he : IsGammaIdempotent γ e) : e ≠ 0 := he.1

/-- A $\gamma$-idempotent satisfies $e\gamma e = e$. -/
theorem IsGammaIdempotent.gmul_self {γ : Γ} {e : M} (he : IsGammaIdempotent γ e) :
    gmul e γ e = e := he.2

/-- The parameter $\gamma$ of any $\gamma$-idempotent is nonzero. -/
theorem IsGammaIdempotent.gamma_ne_zero {γ : Γ} {e : M} (he : IsGammaIdempotent γ e) : γ ≠ 0 := by
  intro hγ; apply he.ne_zero
  have h := he.gmul_self; rw [hγ, gmul_zero_mid] at h; exact h.symm

/-- Zero is never a $\gamma$-idempotent. -/
theorem not_isGammaIdempotent_zero (γ : Γ) : ¬ IsGammaIdempotent γ (0 : M) := fun h ↦ h.ne_zero rfl

/-- Every $\gamma$-unity is a $\gamma$-idempotent. -/
theorem IsGammaUnity.isGammaIdempotent {γ : Γ} {u : M} (hu : IsGammaUnity γ u) :
    IsGammaIdempotent γ u := ⟨hu.ne_zero, hu.gmul_left u⟩

/-- An element $e \in M$ is a nontrivial $\gamma$-idempotent if it is a $\gamma$-idempotent and not
a $\gamma$-unity. -/
def IsNontrivialGammaIdempotent (γ : Γ) (e : M) : Prop :=
  IsGammaIdempotent γ e ∧ ¬ IsGammaUnity γ e

/-- Definitional unfolding of `GammaRing.IsNontrivialGammaIdempotent`. -/
theorem isNontrivialGammaIdempotent_def (γ : Γ) (e : M) :
    IsNontrivialGammaIdempotent γ e = (IsGammaIdempotent γ e ∧ ¬ IsGammaUnity γ e) := by rfl

/-- Logical characterization of `GammaRing.IsNontrivialGammaIdempotent`. -/
@[simp, grind =] theorem isNontrivialGammaIdempotent_iff {γ : Γ} {e : M} :
    IsNontrivialGammaIdempotent γ e ↔ IsGammaIdempotent γ e ∧ ¬ IsGammaUnity γ e := Iff.rfl

/-- Underlying $\gamma$-idempotency of a nontrivial $\gamma$-idempotent. -/
theorem IsNontrivialGammaIdempotent.isGammaIdempotent {γ : Γ} {e : M}
    (he : IsNontrivialGammaIdempotent γ e) : IsGammaIdempotent γ e := he.1

/-- A nontrivial $\gamma$-idempotent is not a $\gamma$-unity. -/
theorem IsNontrivialGammaIdempotent.not_isGammaUnity {γ : Γ} {e : M}
    (he : IsNontrivialGammaIdempotent γ e) : ¬ IsGammaUnity γ e := he.2

/-- A nontrivial $\gamma$-idempotent is nonzero. -/
theorem IsNontrivialGammaIdempotent.ne_zero {γ : Γ} {e : M}
    (he : IsNontrivialGammaIdempotent γ e) : e ≠ 0 := he.1.ne_zero

/-- A nontrivial $\gamma$-idempotent satisfies $e\gamma e = e$. -/
theorem IsNontrivialGammaIdempotent.gmul_self {γ : Γ} {e : M}
    (he : IsNontrivialGammaIdempotent γ e) : gmul e γ e = e := he.1.gmul_self

/-- When $u$ is a $\gamma$-unity, an element $e \in M$ is a nontrivial $\gamma$-idempotent if and
only if $e$ is a $\gamma$-idempotent distinct from $u$. -/
theorem isNontrivialGammaIdempotent_iff_ne_of_isGammaUnity {γ : Γ} {u e : M}
    (hu : IsGammaUnity γ u) :
    IsNontrivialGammaIdempotent γ e ↔ IsGammaIdempotent γ e ∧ e ≠ u :=
  ⟨fun he ↦ ⟨he.1, fun h ↦ he.2 (h ▸ hu)⟩,
    fun ⟨he, hne⟩ ↦ ⟨he, fun heu ↦ hne (heu.eq_of_isGammaUnity hu)⟩⟩

end UnitiesAndIdempotents

end GammaRing

/-! ### 6. Canonical carriers: rectangular matrices, linear maps, products, rings, and algebras -/

namespace Matrix

section NonUnitalMatrix

variable {m n R : Type*} [Fintype m] [Fintype n] [NonUnitalRing R]

/-- Rectangular matrices $M_{m \times n}(R)$ form a Barnes $\Gamma$-ring over transposed matrices
$M_{n \times m}(R)$ under triple matrix multiplication $(X, \alpha, Y) \mapsto X \alpha Y$. -/
instance instGammaRing : GammaRing (Matrix m n R) (Matrix n m R) where
  gmul X α Y := X * α * Y
  gmul_add_left X Y α Z := by simp only [Matrix.add_mul]
  gmul_add_mid X α β Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  gmul_add_right X α Y Z := by simp only [Matrix.mul_add]
  gmul_assoc X Y Z α β := by simp only [Matrix.mul_assoc]

/-- In the rectangular matrix $\Gamma$-ring, `GammaRing.gmul X α Y` is `X * α * Y`. -/
@[simp, grind =] theorem gmul_eq_mul (X : Matrix m n R) (α : Matrix n m R) (Y : Matrix m n R) :
    GammaRing.gmul X α Y = X * α * Y := rfl

end NonUnitalMatrix

section UnitalMatrix

variable {m n R : Type*} [Fintype m] [Fintype n] [Ring R]

/-- Over a unital ring $R$, rectangular matrices $M_{m \times n}(R)$ paired with $M_{n \times m}(R)$
form a Nobusawa $\Gamma$-ring with dual product $(\alpha, X, \beta) \mapsto \alpha X \beta$,
requiring no decidable-equality assumptions on the index types. -/
instance instNobusawaGammaRing : NobusawaGammaRing (Matrix m n R) (Matrix n m R) where
  gmulDual α X β := α * X * β
  gmul_assoc_dual X Y Z α β := by simp only [gmul_eq_mul, Matrix.mul_assoc]
  eq_zero_of_forall_gmul_eq_zero h := by
    classical
    ext r c
    have hrc := congrFun (congrFun (h (Matrix.single c r 1) (Matrix.single c r 1)) c) r
    simpa [gmul_eq_mul] using hrc

/-- In the rectangular matrix Nobusawa $\Gamma$-ring, `NobusawaGammaRing.gmulDual α X β` is
`α * X * β`. -/
@[simp, grind =] theorem gmulDual_eq_mul (α : Matrix n m R) (X : Matrix m n R) (β : Matrix n m R) :
    NobusawaGammaRing.gmulDual α X β = α * X * β := rfl

/-- Over a nontrivial unital ring $R$ on a nonempty finite index type $n$, the identity matrix
$1 \in M_n(R)$ is a $1$-unity. -/
theorem isGammaUnity_one [DecidableEq n] [Nonempty n] [Nontrivial R] :
    GammaRing.IsGammaUnity (1 : Matrix n n R) (1 : Matrix n n R) := by
  refine ⟨?_, fun X ↦ ⟨by simp, by simp⟩⟩
  obtain ⟨i⟩ := ‹Nonempty n›
  exact fun h ↦ one_ne_zero (α := R) (by simpa using congrFun (congrFun h i) i)

/-- Over a nontrivial unital ring $R$, every elementary matrix unit $E_{ij} \in M_{m \times n}(R)$
is an $E_{ji}$-idempotent. -/
theorem isGammaIdempotent_single_one [DecidableEq m] [DecidableEq n] [Nontrivial R]
    (i : m) (j : n) :
    GammaRing.IsGammaIdempotent (Matrix.single j i (1 : R)) (Matrix.single i j (1 : R)) :=
  ⟨fun h ↦ one_ne_zero (α := R) (by simpa using congrFun (congrFun h i) j), by simp⟩

end UnitalMatrix

section RectangularSeparation

/-- Over a characteristic-zero commutative ring $R$, nonempty rectangular matrix spaces
$M_{m \times n}(R)$ paired with $M_{n \times m}(R)$ of distinct finite dimensions
$|m| \neq |n|$ admit no $\gamma$-unity: any $u, \gamma$ satisfying $u\gamma X = X = X\gamma u$ for
all $X$ would satisfy $u\gamma = I_m$ and $\gamma u = I_n$, contradicting
$\mathrm{tr}(u\gamma) = \mathrm{tr}(\gamma u)$. -/
theorem not_isGammaUnity_of_card_ne {m n R : Type*} [Fintype m] [Fintype n] [Nonempty m]
    [Nonempty n] [CommRing R] [CharZero R] (hcard : Fintype.card m ≠ Fintype.card n)
    (γ : Matrix n m R) (u : Matrix m n R) : ¬ GammaRing.IsGammaUnity γ u := by
  classical
  rintro ⟨_, hu⟩
  obtain ⟨r₀⟩ := ‹Nonempty m›
  obtain ⟨c₀⟩ := ‹Nonempty n›
  have hug : u * γ = (1 : Matrix m m R) := by
    ext i j
    have hij := congrFun (congrFun (hu (Matrix.single j c₀ 1)).1 i) c₀
    simpa [Matrix.single_apply, Matrix.one_apply, eq_comm] using hij
  have hgu : γ * u = (1 : Matrix n n R) := by
    ext i j
    have hij := congrFun (congrFun (hu (Matrix.single r₀ i 1)).2 r₀) j
    rw [gmul_eq_mul, Matrix.mul_assoc] at hij
    simpa [Matrix.single_apply, Matrix.one_apply] using hij
  have htr : Matrix.trace (u * γ) = Matrix.trace (γ * u) := Matrix.trace_mul_comm u γ
  rw [hug, hgu, Matrix.trace_one, Matrix.trace_one] at htr
  exact hcard (Nat.cast_injective htr)

/-- Concrete separation benchmark: $2 \times 3$ rational matrices `Matrix (Fin 2) (Fin 3) ℚ`
paired with `Matrix (Fin 3) (Fin 2) ℚ` have no $\gamma$-unity for any $\gamma$ and $u$. -/
theorem not_isGammaUnity_fin_two_three_rat (γ : Matrix (Fin 3) (Fin 2) ℚ)
    (u : Matrix (Fin 2) (Fin 3) ℚ) : ¬ GammaRing.IsGammaUnity γ u :=
  not_isGammaUnity_of_card_ne (by decide) γ u

/-- Concrete witness: `Matrix.single 0 0 (1 : ℚ)` in `Matrix (Fin 2) (Fin 3) ℚ` is a nontrivial
$\gamma$-idempotent for `γ = Matrix.single 0 0 (1 : ℚ)` in `Matrix (Fin 3) (Fin 2) ℚ`. -/
theorem isNontrivialGammaIdempotent_single_zero_fin_two_three_rat :
    GammaRing.IsNontrivialGammaIdempotent
      (Matrix.single (0 : Fin 3) (0 : Fin 2) (1 : ℚ))
      (Matrix.single (0 : Fin 2) (0 : Fin 3) (1 : ℚ)) :=
  ⟨isGammaIdempotent_single_one 0 0, not_isGammaUnity_fin_two_three_rat _ _⟩

/-- Concrete existence benchmark: `Matrix (Fin 2) (Fin 3) ℚ` admits nontrivial
$\gamma$-idempotents despite possessing no $\gamma$-unity. -/
theorem exists_isNontrivialGammaIdempotent_fin_two_three_rat :
    ∃ (γ : Matrix (Fin 3) (Fin 2) ℚ) (e : Matrix (Fin 2) (Fin 3) ℚ),
      GammaRing.IsNontrivialGammaIdempotent γ e :=
  ⟨_, _, isNontrivialGammaIdempotent_single_zero_fin_two_three_rat⟩

end RectangularSeparation

end Matrix

namespace LinearMap

section ModuleHomGammaRing

variable {R A B : Type*} [Semiring R] [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]

/-- Linear maps $\mathrm{Hom}_R(A, B)$ form a Barnes $\Gamma$-ring over $\mathrm{Hom}_R(B, A)$
under triple composition $(f_1, g, f_2) \mapsto (f_1 \circ g) \circ f_2$. -/
instance instGammaRing : GammaRing (A →ₗ[R] B) (B →ₗ[R] A) where
  gmul f₁ g f₂ := (f₁.comp g).comp f₂
  gmul_add_left f₁ f₂ g h := by ext x; simp
  gmul_add_mid f₁ g₁ g₂ f₂ := by ext x; simp
  gmul_add_right f₁ g f₂ f₃ := by ext x; simp
  gmul_assoc f₁ f₂ f₃ g₁ g₂ := by ext x; rfl

/-- Composition formula for `GammaRing.gmul` on $R$-linear maps. -/
theorem gmul_eq_comp (f₁ : A →ₗ[R] B) (g : B →ₗ[R] A) (f₂ : A →ₗ[R] B) :
    GammaRing.gmul f₁ g f₂ = (f₁.comp g).comp f₂ := rfl

/-- Pointwise evaluation of `GammaRing.gmul` on $R$-linear maps. -/
@[simp, grind =] theorem gmul_apply (f₁ : A →ₗ[R] B) (g : B →ₗ[R] A) (f₂ : A →ₗ[R] B) (x : A) :
    GammaRing.gmul f₁ g f₂ x = f₁ (g (f₂ x)) := rfl

/-- On any nontrivial $R$-module $A$, the identity map $\mathrm{id}_A \in \mathrm{End}_R(A)$ is an
$\mathrm{id}_A$-unity. -/
theorem isGammaUnity_id [Nontrivial A] :
    GammaRing.IsGammaUnity (LinearMap.id : A →ₗ[R] A) (LinearMap.id : A →ₗ[R] A) := by
  refine ⟨?_, fun f ↦ ⟨by ext x; rfl, by ext x; rfl⟩⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  exact fun hid ↦ hx (by simpa using DFunLike.congr_fun hid x)

end ModuleHomGammaRing

end LinearMap

namespace Prod

section ProductGammaRing

variable {M₁ Γ₁ M₂ Γ₂ : Type*}
  [AddCommGroup M₁] [AddCommGroup Γ₁] [AddCommGroup M₂] [AddCommGroup Γ₂]

/-- Binary Cartesian products of Barnes $\Gamma$-rings form a Barnes $\Gamma$-ring under
coordinatewise ternary multiplication. -/
instance instGammaRing [GammaRing M₁ Γ₁] [GammaRing M₂ Γ₂] :
    GammaRing (M₁ × M₂) (Γ₁ × Γ₂) where
  gmul x α y := (GammaRing.gmul x.1 α.1 y.1, GammaRing.gmul x.2 α.2 y.2)
  gmul_add_left x y α z :=
    Prod.ext (GammaRing.gmul_add_left x.1 y.1 α.1 z.1) (GammaRing.gmul_add_left x.2 y.2 α.2 z.2)
  gmul_add_mid x α β y :=
    Prod.ext (GammaRing.gmul_add_mid x.1 α.1 β.1 y.1) (GammaRing.gmul_add_mid x.2 α.2 β.2 y.2)
  gmul_add_right x α y z :=
    Prod.ext (GammaRing.gmul_add_right x.1 α.1 y.1 z.1) (GammaRing.gmul_add_right x.2 α.2 y.2 z.2)
  gmul_assoc x y z α β :=
    Prod.ext (GammaRing.gmul_assoc x.1 y.1 z.1 α.1 β.1) (GammaRing.gmul_assoc x.2 y.2 z.2 α.2 β.2)

/-- First projection of `GammaRing.gmul` on a Cartesian product of $\Gamma$-rings. -/
@[simp, grind =] theorem fst_gmul [GammaRing M₁ Γ₁] [GammaRing M₂ Γ₂]
    (x : M₁ × M₂) (α : Γ₁ × Γ₂) (y : M₁ × M₂) :
    (GammaRing.gmul x α y).1 = GammaRing.gmul x.1 α.1 y.1 := rfl

/-- Second projection of `GammaRing.gmul` on a Cartesian product of $\Gamma$-rings. -/
@[simp, grind =] theorem snd_gmul [GammaRing M₁ Γ₁] [GammaRing M₂ Γ₂]
    (x : M₁ × M₂) (α : Γ₁ × Γ₂) (y : M₁ × M₂) :
    (GammaRing.gmul x α y).2 = GammaRing.gmul x.2 α.2 y.2 := rfl

/-- Pairwise evaluation of `GammaRing.gmul` on explicit pairs in a product $\Gamma$-ring. -/
@[simp, grind =] theorem mk_gmul_mk [GammaRing M₁ Γ₁] [GammaRing M₂ Γ₂]
    (x₁ : M₁) (x₂ : M₂) (α₁ : Γ₁) (α₂ : Γ₂) (y₁ : M₁) (y₂ : M₂) :
    GammaRing.gmul (x₁, x₂) (α₁, α₂) (y₁, y₂) =
      (GammaRing.gmul x₁ α₁ y₁, GammaRing.gmul x₂ α₂ y₂) := rfl

/-- Binary Cartesian products of Nobusawa $\Gamma$-rings form a Nobusawa $\Gamma$-ring under
coordinatewise dual multiplication. -/
instance instNobusawaGammaRing [NobusawaGammaRing M₁ Γ₁] [NobusawaGammaRing M₂ Γ₂] :
    NobusawaGammaRing (M₁ × M₂) (Γ₁ × Γ₂) where
  gmulDual α x β := (NobusawaGammaRing.gmulDual α.1 x.1 β.1, NobusawaGammaRing.gmulDual α.2 x.2 β.2)
  gmul_assoc_dual x y z α β :=
    Prod.ext (NobusawaGammaRing.gmul_assoc_dual x.1 y.1 z.1 α.1 β.1)
      (NobusawaGammaRing.gmul_assoc_dual x.2 y.2 z.2 α.2 β.2)
  eq_zero_of_forall_gmul_eq_zero h :=
    Prod.ext
      (NobusawaGammaRing.eq_zero_of_forall_gmul_eq_zero (M := M₁) fun x₁ y₁ ↦
        congrArg Prod.fst (h (x₁, 0) (y₁, 0)))
      (NobusawaGammaRing.eq_zero_of_forall_gmul_eq_zero (M := M₂) fun x₂ y₂ ↦
        congrArg Prod.snd (h (0, x₂) (0, y₂)))

/-- First projection of `NobusawaGammaRing.gmulDual` on a product Nobusawa $\Gamma$-ring. -/
@[simp, grind =] theorem fst_gmulDual [NobusawaGammaRing M₁ Γ₁] [NobusawaGammaRing M₂ Γ₂]
    (α : Γ₁ × Γ₂) (x : M₁ × M₂) (β : Γ₁ × Γ₂) :
    (NobusawaGammaRing.gmulDual α x β).1 = NobusawaGammaRing.gmulDual α.1 x.1 β.1 := rfl

/-- Second projection of `NobusawaGammaRing.gmulDual` on a product Nobusawa $\Gamma$-ring. -/
@[simp, grind =] theorem snd_gmulDual [NobusawaGammaRing M₁ Γ₁] [NobusawaGammaRing M₂ Γ₂]
    (α : Γ₁ × Γ₂) (x : M₁ × M₂) (β : Γ₁ × Γ₂) :
    (NobusawaGammaRing.gmulDual α x β).2 = NobusawaGammaRing.gmulDual α.2 x.2 β.2 := rfl

/-- Pairwise evaluation of `NobusawaGammaRing.gmulDual` on explicit pairs. -/
@[simp, grind =] theorem mk_gmulDual_mk [NobusawaGammaRing M₁ Γ₁] [NobusawaGammaRing M₂ Γ₂]
    (α₁ : Γ₁) (α₂ : Γ₂) (x₁ : M₁) (x₂ : M₂) (β₁ : Γ₁) (β₂ : Γ₂) :
    NobusawaGammaRing.gmulDual (α₁, α₂) (x₁, x₂) (β₁, β₂) =
      (NobusawaGammaRing.gmulDual α₁ x₁ β₁, NobusawaGammaRing.gmulDual α₂ x₂ β₂) := rfl

end ProductGammaRing

end Prod

/-! ### 7. Scoped self-ring and algebra $\Gamma$-ring structures -/

namespace GammaRing

/-- Every non-unital associative ring $R$ is canonically a Barnes $\Gamma$-ring over itself under
$(x, \alpha, y) \mapsto x * \alpha * y$. Activated via `open scoped SelfGammaRing`. -/
@[expose, instance_reducible]
def ofNonUnitalRing (R : Type u) [NonUnitalRing R] : GammaRing R R where
  gmul x α y := x * α * y
  gmul_add_left x y α z := by simp only [add_mul]
  gmul_add_mid x α β y := by simp only [mul_add, add_mul]
  gmul_add_right x α y z := by simp only [mul_add]
  gmul_assoc x y z α β := by simp only [mul_assoc]

/-- Direct evaluation of ternary multiplication in `GammaRing.ofNonUnitalRing`. -/
@[simp, grind =] theorem ofNonUnitalRing_gmul (R : Type u) [NonUnitalRing R] (x α y : R) :
    @gmul R R _ _ (ofNonUnitalRing R) x α y = x * α * y := rfl

/-- Every non-unital $R$-algebra $A$ over a commutative ring $R$ (modeled by
`[Module R A] [IsScalarTower R A A] [SMulCommClass R A A]`) forms a Barnes $\Gamma$-ring over $R$
with $(a, r, b) \mapsto r \bullet (a * b)$. -/
@[expose, instance_reducible]
def ofNonUnitalAlgebra (R : Type u) (A : Type v) [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] : GammaRing A R where
  gmul a r b := r • (a * b)
  gmul_add_left a₁ a₂ r b := by rw [add_mul, smul_add]
  gmul_add_mid a r₁ r₂ b := add_smul r₁ r₂ (a * b)
  gmul_add_right a r b₁ b₂ := by rw [mul_add, smul_add]
  gmul_assoc a b c r s := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, mul_comm s r, mul_assoc]

/-- Direct evaluation of ternary multiplication in `GammaRing.ofNonUnitalAlgebra`. -/
@[simp, grind =] theorem ofNonUnitalAlgebra_gmul (R : Type u) (A : Type v) [CommRing R]
    [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (a : A) (r : R) (b : A) :
    @gmul A R _ _ (ofNonUnitalAlgebra R A) a r b = r • (a * b) := rfl

/-- Every unital $R$-algebra $A$ over a commutative ring $R$ forms a Barnes $\Gamma$-ring over $R$
with $(a, r, b) \mapsto r \bullet (a * b)$. Activated via `open scoped AlgebraGammaRing`. -/
@[expose, instance_reducible]
def ofAlgebra (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A] : GammaRing A R :=
  ofNonUnitalAlgebra R A

/-- Unfolding of `GammaRing.ofAlgebra` in terms of `GammaRing.ofNonUnitalAlgebra`. -/
theorem ofAlgebra_def (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A] :
    ofAlgebra R A = ofNonUnitalAlgebra R A := rfl

/-- Direct evaluation of ternary multiplication in `GammaRing.ofAlgebra`. -/
@[simp, grind =] theorem ofAlgebra_gmul (R : Type u) (A : Type v) [CommRing R] [Ring A]
    [Algebra R A] (a : A) (r : R) (b : A) :
    @gmul A R _ _ (ofAlgebra R A) a r b = r • (a * b) := rfl

end GammaRing

namespace NobusawaGammaRing

/-- Every unital associative ring $R$ is canonically a Nobusawa $\Gamma$-ring over itself under
$(x, \alpha, y) \mapsto x * \alpha * y$ and $(\alpha, x, \beta) \mapsto \alpha * x * \beta$. -/
@[expose, instance_reducible]
def ofRing (R : Type u) [Ring R] : NobusawaGammaRing R R where
  __ := GammaRing.ofNonUnitalRing R
  gmulDual α x β := α * x * β
  gmul_assoc_dual x y z α β := by
    change x * α * y * β * z = x * (α * y * β) * z; simp only [mul_assoc]
  eq_zero_of_forall_gmul_eq_zero h := by
    have h1 : (1 : R) * _ * 1 = 0 := h 1 1; simpa using h1

/-- Direct evaluation of dual multiplication in `NobusawaGammaRing.ofRing`. -/
@[simp, grind =] theorem ofRing_gmulDual (R : Type u) [Ring R] (α x β : R) :
    @gmulDual R R _ _ (ofRing R) α x β = α * x * β := rfl

end NobusawaGammaRing

scoped[PaperLib.SelfGammaRing] attribute [instance]
  GammaRing.ofNonUnitalRing NobusawaGammaRing.ofRing
scoped[PaperLib.AlgebraGammaRing] attribute [instance] GammaRing.ofAlgebra

namespace GammaRing

section ScopedSelfEvaluation

open scoped PaperLib.SelfGammaRing

/-- Under `open scoped PaperLib.SelfGammaRing`, `GammaRing.gmul` on a non-unital ring $R$
simplifies to $x * \alpha * y$. -/
@[simp, grind =] theorem self_gmul_eq_mul {R : Type u} [NonUnitalRing R] (x α y : R) :
    gmul x α y = x * α * y := rfl

end ScopedSelfEvaluation

section ScopedAlgebraEvaluation

open scoped PaperLib.AlgebraGammaRing

/-- Under `open scoped PaperLib.AlgebraGammaRing`, `GammaRing.gmul` on an $R$-algebra $A$
simplifies to $r \bullet (a * b)$. -/
@[simp, grind =] theorem algebra_gmul_eq_smul_mul {R : Type u} {A : Type v} [CommRing R] [Ring A]
    [Algebra R A] (a : A) (r : R) (b : A) : gmul a r b = r • (a * b) := rfl

/-- Strictness of Barnes' generalization over Nobusawa's axiom: the Barnes $\Gamma$-ring
`GammaRing.ofAlgebra ℤ (ℤ × ℤ)` on $A = \mathbb{Z} \times \mathbb{Z}$ over $\Gamma = \mathbb{Z}$
admits no dual ternary product `gmulDual : ℤ → ℤ × ℤ → ℤ → ℤ` satisfying
$(x\alpha y)\beta z = x(\mathrm{gmulDual}\;\alpha\;y\;\beta)z$. -/
theorem not_exists_gmulDual_prod_int_algebra :
    ¬ ∃ gmulDual : ℤ → ℤ × ℤ → ℤ → ℤ,
      ∀ (x y z : ℤ × ℤ) (α β : ℤ),
        gmul (gmul x α y) β z = gmul x (gmulDual α y β) z := by
  rintro ⟨d, hd⟩
  have h1 := congrArg Prod.fst (hd (1, 0) (1, 0) (1, 1) 1 1)
  have h2 := congrArg Prod.snd (hd (0, 1) (1, 0) (1, 1) 1 1)
  simp only [algebra_gmul_eq_smul_mul, Prod.mk_mul_mk, mul_one, mul_zero, one_smul,
    Prod.smul_mk, zsmul_eq_mul] at h1 h2
  exact one_ne_zero (h1.trans h2.symm)

end ScopedAlgebraEvaluation

end GammaRing

namespace NobusawaGammaRing

section ScopedSelfDualEvaluation

open scoped PaperLib.SelfGammaRing

/-- Under `open scoped PaperLib.SelfGammaRing`, `NobusawaGammaRing.gmulDual` on a unital ring $R$
simplifies to $\alpha * x * \beta$. -/
@[simp, grind =] theorem self_gmulDual_eq_mul {R : Type u} [Ring R] (α x β : R) :
    gmulDual α x β = α * x * β := rfl

end ScopedSelfDualEvaluation

end NobusawaGammaRing

end PaperLib
