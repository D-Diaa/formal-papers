/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Nine Lemma Diagram Chases and First Cohomology of Linear Involutions

This module develops elementwise homological diagram chases for module grids together with the
first group cohomology of a linear involution over an arbitrary ring, extending
`PaperLib.Algebra.CharP.Two`:

1. **Three-by-three Nine Lemma diagram chases (`PaperLib.LinearMap`)**: sharp elementwise chases
   on commutative $3 \times 3$ and four-column resolution grids of $R$-linear maps, deriving
   bottom-row surjectivity over a semiring, bottom-row injectivity, middle exactness
   (`Function.Exact`), and full bottom-row short exactness over a ring.
2. **First group cohomology of a linear involution (`PaperLib.Module.End`)**: for
   $\sigma \in \mathrm{End}_R(M)$ over any ring $R$, the fixed submodule $\ker(1 - \sigma)$, the
   anti-fixed submodule $\ker(1 + \sigma)$, the coboundary operator
   $1 - \sigma : M \to \ker(1 + \sigma)$ when $\sigma^2 = 1$, and first involution cohomology
   $H^1(\langle \sigma \rangle, M)$, equipped with its canonical $\mathbb{F}_2$-vector space
   structure, equivariant functoriality (`involutionH1Map`, `involutionH1Congr`), vanishing when
   $2 \in R^\times$, guarded finite-rank $\mathbb{F}_2$-basis isomorphism, and integral separation
   results on $\mathbb{Z}$ versus $R \times R$.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Module.End.involutionFixed`, `PaperLib.Module.End.involutionAntiFixed`: fixed
  (`+1`-eigenspace) and anti-fixed (`-1`-eigenspace) submodules of `σ : Module.End R M`.
- `PaperLib.Module.End.oneSubToAntiFixed`, `PaperLib.Module.End.involutionCoboundary`:
  coboundary operator `1 - σ : M →ₗ[R] involutionAntiFixed σ` (for `σ * σ = 1`) and coboundary
  submodule `((1 - σ)(M)) ∩ ker (1 + σ)`.
- `PaperLib.Module.End.InvolutionH1`, `PaperLib.Module.End.InvolutionH1.instAddCommGroup`,
  `PaperLib.Module.End.InvolutionH1.mk`, `PaperLib.Module.End.InvolutionH1.instModuleZModTwo`:
  first involution cohomology `H¹(⟨σ⟩, M)` with its quotient homomorphism and canonical
  `ZMod 2`-vector space structure.
- `PaperLib.Module.End.involutionAntiFixedMap`, `PaperLib.Module.End.involutionH1Map`,
  `PaperLib.Module.End.involutionH1Congr`: equivariant restriction, covariant `ZMod 2`-linear
  pushforward, and equivariant equivalence on `InvolutionH1`.
- `PaperLib.Module.End.involutionFixedAntiFixedEquiv`,
  `PaperLib.Module.End.involutionH1EquivFinZModTwo`,
  `PaperLib.Module.End.involutionH1NegOneIntEquiv`: eigenspace splitting when `2` is invertible,
  finite-rank `ZMod 2`-basis isomorphism, and explicit `ZMod 2` isomorphism for `-1` on `ℤ`.

## Main results

- `PaperLib.LinearMap.surjective_bottom_of_surjective_middle_and_column`,
  `PaperLib.LinearMap.injective_bottom_of_injective_rows_and_columns`,
  `PaperLib.LinearMap.injective_bottom_of_exact`,
  `PaperLib.LinearMap.exact_bottom_of_exact_rows_and_columns`,
  `PaperLib.LinearMap.exact_bottom_of_exact`, `PaperLib.LinearMap.exact_bottom_of_surjective_top`,
  `PaperLib.LinearMap.shortExact_bottom_of_nine_lemma`: elementwise $3 \times 3$ and four-column
  Nine Lemma diagram chases for $R$-linear maps.
- `PaperLib.Module.End.involutionCoboundary_eq_top_of_isUnit_two`,
  `PaperLib.Module.End.surjective_oneSubToAntiFixed_of_isUnit_two`,
  `PaperLib.Module.End.subsingleton_involutionH1_of_isUnit_two`: vanishing of `InvolutionH1 σ`
  when `2` is a unit in `R`.
- `PaperLib.Module.End.natCard_involutionH1_eq_two_pow_finrank`: cardinality `2 ^ finrank` for
  finite-dimensional `InvolutionH1 σ`.
- `PaperLib.Module.End.nontrivial_involutionH1_neg_one_int`,
  `PaperLib.Module.End.finrank_involutionH1_neg_one_int`,
  `PaperLib.Module.End.subsingleton_involutionH1_swapProd`: integral separation between
  `-1 : Module.End ℤ ℤ` (`dim = 1`) and coordinate swap `swapProd R` (`H¹ = 0`).

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Springer New York, NY,
  Ch. III, Sections 1--2; Ch. XX, Sections 1--2, doi:10.1007/978-1-4613-0041-0,
  ISBN 978-0-387-95385-4.
* [H. Cartan and S. Eilenberg, *Homological algebra*][cartan-eilenberg-1956] (1956),
  Princeton University Press, Princeton, NJ, Ch. I, Section 2; Ch. XII, Section 7, MR0077480.
-/

public section

open Module.End (evenProj oddProj involutionEigenspaceEquiv swapProd)

namespace PaperLib

/-! ### The Three-by-Three Nine Lemma for Linear Maps -/

namespace LinearMap

section SurjectiveSquare

variable {R Bₖ E Cₖ Z : Type*} [Semiring R]
  [AddCommMonoid Bₖ] [Module R Bₖ] [AddCommMonoid E] [Module R E]
  [AddCommMonoid Cₖ] [Module R Cₖ] [AddCommMonoid Z] [Module R Z]

/-- Over a semiring `R`, in a commutative square of `R`-linear maps satisfying
`∀ b, dC (vₖ b) = vE (dB b)`, if `dB` and `vE` are surjective, then `dC` is surjective. -/
theorem surjective_bottom_of_surjective_middle_and_column
    (dB : Bₖ →ₗ[R] E) (dC : Cₖ →ₗ[R] Z) (vₖ : Bₖ →ₗ[R] Cₖ) (vE : E →ₗ[R] Z)
    (hdB : Function.Surjective dB) (hvE : Function.Surjective vE)
    (hcomm : ∀ b : Bₖ, dC (vₖ b) = vE (dB b)) :
    Function.Surjective dC := by
  intro z
  rcases hvE z with ⟨e, rfl⟩
  rcases hdB e with ⟨b, rfl⟩
  exact ⟨vₖ b, hcomm b⟩

end SurjectiveSquare

section NineLemmaChase

variable {R A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ C₁ C₂ C₃ : Type*} [Ring R]
  [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
  [AddCommGroup A₃] [Module R A₃] [AddCommGroup A₄] [Module R A₄]
  [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
  [AddCommGroup B₃] [Module R B₃] [AddCommGroup B₄] [Module R B₄]
  [AddCommGroup C₁] [Module R C₁] [AddCommGroup C₂] [Module R C₂]
  [AddCommGroup C₃] [Module R C₃]

/-- Over a ring `R`, in a commutative $3 \times 3$ grid of `R`-linear maps, if `v₁ : B₁ →ₗ[R] C₁`
is surjective, `u₃ : A₃ →ₗ[R] B₃` and `dB₁ : B₁ →ₗ[R] B₂` are injective, `v₁ ∘ u₁ = 0`,
`ker v₂ ⊆ range u₂`, `dB₂ ∘ dB₁ = 0`, and `ker dA₂ ⊆ range dA₁`, then `dC₁ : C₁ →ₗ[R] C₂` is
injective. -/
theorem injective_bottom_of_injective_rows_and_columns
    (dA₁ : A₁ →ₗ[R] A₂) (dA₂ : A₂ →ₗ[R] A₃) (dB₁ : B₁ →ₗ[R] B₂) (dB₂ : B₂ →ₗ[R] B₃)
    (dC₁ : C₁ →ₗ[R] C₂) (u₁ : A₁ →ₗ[R] B₁) (u₂ : A₂ →ₗ[R] B₂) (u₃ : A₃ →ₗ[R] B₃)
    (v₁ : B₁ →ₗ[R] C₁) (v₂ : B₂ →ₗ[R] C₂)
    (hv₁ : Function.Surjective v₁) (hu₃ : Function.Injective u₃) (hdB₁ : Function.Injective dB₁)
    (hcol₁ : ∀ a₁ : A₁, v₁ (u₁ a₁) = 0)
    (hcol₂ : ∀ b₂ : B₂, v₂ b₂ = 0 → ∃ a₂ : A₂, u₂ a₂ = b₂)
    (hcomm_u₁ : ∀ a₁ : A₁, dB₁ (u₁ a₁) = u₂ (dA₁ a₁))
    (hcomm_u₂ : ∀ a₂ : A₂, dB₂ (u₂ a₂) = u₃ (dA₂ a₂))
    (hcomm_v₁ : ∀ b₁ : B₁, dC₁ (v₁ b₁) = v₂ (dB₁ b₁))
    (hB_comp₁ : ∀ b₁ : B₁, dB₂ (dB₁ b₁) = 0)
    (hexact_A₂ : ∀ a₂ : A₂, dA₂ a₂ = 0 → ∃ a₁ : A₁, dA₁ a₁ = a₂) :
    Function.Injective dC₁ := by
  rw [injective_iff_map_eq_zero]
  intro c₁ hc₁
  rcases hv₁ c₁ with ⟨b₁, rfl⟩
  rcases hcol₂ (dB₁ b₁) (by rw [← hcomm_v₁ b₁, hc₁]) with ⟨a₂, ha₂⟩
  have hu₃_zero : u₃ (dA₂ a₂) = 0 := by rw [← hcomm_u₂ a₂, ha₂, hB_comp₁ b₁]
  rcases hexact_A₂ a₂ (hu₃ (by rw [hu₃_zero, map_zero])) with ⟨a₁, rfl⟩
  have hb₁ : u₁ a₁ = b₁ := hdB₁ ((hcomm_u₁ a₁).trans ha₂)
  rw [← hb₁, hcol₁ a₁]

/-- Exact-sequence form of `PaperLib.LinearMap.injective_bottom_of_injective_rows_and_columns` in
terms of `Function.Exact u₂ v₂` and `Function.Exact dA₁ dA₂`. -/
theorem injective_bottom_of_exact
    (dA₁ : A₁ →ₗ[R] A₂) (dA₂ : A₂ →ₗ[R] A₃) (dB₁ : B₁ →ₗ[R] B₂) (dB₂ : B₂ →ₗ[R] B₃)
    (dC₁ : C₁ →ₗ[R] C₂) (u₁ : A₁ →ₗ[R] B₁) (u₂ : A₂ →ₗ[R] B₂) (u₃ : A₃ →ₗ[R] B₃)
    (v₁ : B₁ →ₗ[R] C₁) (v₂ : B₂ →ₗ[R] C₂)
    (hv₁ : Function.Surjective v₁) (hu₃ : Function.Injective u₃) (hdB₁ : Function.Injective dB₁)
    (hcol₁ : ∀ a₁ : A₁, v₁ (u₁ a₁) = 0) (hcol₂ : Function.Exact u₂ v₂)
    (hcomm_u₁ : ∀ a₁ : A₁, dB₁ (u₁ a₁) = u₂ (dA₁ a₁))
    (hcomm_u₂ : ∀ a₂ : A₂, dB₂ (u₂ a₂) = u₃ (dA₂ a₂))
    (hcomm_v₁ : ∀ b₁ : B₁, dC₁ (v₁ b₁) = v₂ (dB₁ b₁))
    (hB_comp₁ : ∀ b₁ : B₁, dB₂ (dB₁ b₁) = 0)
    (hexact_A₂ : Function.Exact dA₁ dA₂) :
    Function.Injective dC₁ :=
  injective_bottom_of_injective_rows_and_columns dA₁ dA₂ dB₁ dB₂ dC₁ u₁ u₂ u₃ v₁ v₂
    hv₁ hu₃ hdB₁ hcol₁ (fun b₂ hb₂ ↦ (hcol₂ b₂).mp hb₂) hcomm_u₁ hcomm_u₂ hcomm_v₁ hB_comp₁
    (fun a₂ ha₂ ↦ (hexact_A₂ a₂).mp ha₂)

/-- Over a ring `R`, in a commutative four-column resolution grid of `R`-linear maps where `v₁` and
`v₂` are surjective, `u₄` is injective, `v₂ ∘ u₂ = 0`, `ker v₃ ⊆ range u₃`, `dB₂ ∘ dB₁ = 0`,
`dB₃ ∘ dB₂ = 0`, `ker dA₃ ⊆ range dA₂`, and `ker dB₂ ⊆ range dB₁`, the bottom row satisfies
`LinearMap.range dC₁ = LinearMap.ker dC₂`. -/
theorem exact_bottom_of_exact_rows_and_columns
    (dA₂ : A₂ →ₗ[R] A₃) (dA₃ : A₃ →ₗ[R] A₄)
    (dB₁ : B₁ →ₗ[R] B₂) (dB₂ : B₂ →ₗ[R] B₃) (dB₃ : B₃ →ₗ[R] B₄)
    (dC₁ : C₁ →ₗ[R] C₂) (dC₂ : C₂ →ₗ[R] C₃)
    (u₂ : A₂ →ₗ[R] B₂) (u₃ : A₃ →ₗ[R] B₃) (u₄ : A₄ →ₗ[R] B₄)
    (v₁ : B₁ →ₗ[R] C₁) (v₂ : B₂ →ₗ[R] C₂) (v₃ : B₃ →ₗ[R] C₃)
    (hv₁ : Function.Surjective v₁) (hv₂ : Function.Surjective v₂) (hu₄ : Function.Injective u₄)
    (hcol₂ : ∀ a₂ : A₂, v₂ (u₂ a₂) = 0)
    (hcol₃ : ∀ b₃ : B₃, v₃ b₃ = 0 → ∃ a₃ : A₃, u₃ a₃ = b₃)
    (hcomm_u₂ : ∀ a₂ : A₂, dB₂ (u₂ a₂) = u₃ (dA₂ a₂))
    (hcomm_u₃ : ∀ a₃ : A₃, dB₃ (u₃ a₃) = u₄ (dA₃ a₃))
    (hcomm_v₁ : ∀ b₁ : B₁, dC₁ (v₁ b₁) = v₂ (dB₁ b₁))
    (hcomm_v₂ : ∀ b₂ : B₂, dC₂ (v₂ b₂) = v₃ (dB₂ b₂))
    (hB_comp₁ : ∀ b₁ : B₁, dB₂ (dB₁ b₁) = 0) (hB_comp₂ : ∀ b₂ : B₂, dB₃ (dB₂ b₂) = 0)
    (hexact_A₃ : ∀ a₃ : A₃, dA₃ a₃ = 0 → ∃ a₂ : A₂, dA₂ a₂ = a₃)
    (hexact_B₂ : ∀ b₂ : B₂, dB₂ b₂ = 0 → ∃ b₁ : B₁, dB₁ b₁ = b₂) :
    LinearMap.range dC₁ = LinearMap.ker dC₂ := by
  ext c₂
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  refine ⟨?_, ?_⟩
  · rintro ⟨c₁, rfl⟩
    rcases hv₁ c₁ with ⟨b₁, rfl⟩
    rw [hcomm_v₁ b₁, hcomm_v₂ (dB₁ b₁), hB_comp₁ b₁, map_zero]
  · intro hc₂
    rcases hv₂ c₂ with ⟨b₂, rfl⟩
    rcases hcol₃ (dB₂ b₂) (by rw [← hcomm_v₂ b₂, hc₂]) with ⟨a₃, ha₃⟩
    have hu₄_zero : u₄ (dA₃ a₃) = 0 := by rw [← hcomm_u₃ a₃, ha₃, hB_comp₂ b₂]
    rcases hexact_A₃ a₃ (hu₄ (by rw [hu₄_zero, map_zero])) with ⟨a₂, rfl⟩
    rcases hexact_B₂ (b₂ - u₂ a₂) (by rw [map_sub, hcomm_u₂ a₂, ha₃, sub_self]) with ⟨b₁, hb₁⟩
    exact ⟨v₁ b₁, by rw [hcomm_v₁ b₁, hb₁, map_sub, hcol₂ a₂, sub_zero]⟩

/-- Exact-sequence form of `PaperLib.LinearMap.exact_bottom_of_exact_rows_and_columns` in terms of
`Function.Exact`. -/
theorem exact_bottom_of_exact
    (dA₂ : A₂ →ₗ[R] A₃) (dA₃ : A₃ →ₗ[R] A₄)
    (dB₁ : B₁ →ₗ[R] B₂) (dB₂ : B₂ →ₗ[R] B₃) (dB₃ : B₃ →ₗ[R] B₄)
    (dC₁ : C₁ →ₗ[R] C₂) (dC₂ : C₂ →ₗ[R] C₃)
    (u₂ : A₂ →ₗ[R] B₂) (u₃ : A₃ →ₗ[R] B₃) (u₄ : A₄ →ₗ[R] B₄)
    (v₁ : B₁ →ₗ[R] C₁) (v₂ : B₂ →ₗ[R] C₂) (v₃ : B₃ →ₗ[R] C₃)
    (hv₁ : Function.Surjective v₁) (hv₂ : Function.Surjective v₂) (hu₄ : Function.Injective u₄)
    (hcol₂ : ∀ a₂ : A₂, v₂ (u₂ a₂) = 0) (hcol₃ : Function.Exact u₃ v₃)
    (hcomm_u₂ : ∀ a₂ : A₂, dB₂ (u₂ a₂) = u₃ (dA₂ a₂))
    (hcomm_u₃ : ∀ a₃ : A₃, dB₃ (u₃ a₃) = u₄ (dA₃ a₃))
    (hcomm_v₁ : ∀ b₁ : B₁, dC₁ (v₁ b₁) = v₂ (dB₁ b₁))
    (hcomm_v₂ : ∀ b₂ : B₂, dC₂ (v₂ b₂) = v₃ (dB₂ b₂))
    (hB_comp₂ : ∀ b₂ : B₂, dB₃ (dB₂ b₂) = 0)
    (hexact_A₃ : Function.Exact dA₂ dA₃) (hexact_B₂ : Function.Exact dB₁ dB₂) :
    Function.Exact dC₁ dC₂ := by
  rw [LinearMap.exact_iff]
  exact (exact_bottom_of_exact_rows_and_columns dA₂ dA₃ dB₁ dB₂ dB₃ dC₁ dC₂ u₂ u₃ u₄ v₁ v₂ v₃
    hv₁ hv₂ hu₄ hcol₂ (fun b₃ hb₃ ↦ (hcol₃ b₃).mp hb₃) hcomm_u₂ hcomm_u₃ hcomm_v₁ hcomm_v₂
    (fun b₁ ↦ hexact_B₂.apply_apply_eq_zero b₁) hB_comp₂
    (fun a₃ ha₃ ↦ (hexact_A₃ a₃).mp ha₃) (fun b₂ hb₂ ↦ (hexact_B₂ b₂).mp hb₂)).symm

/-- Classical $3 \times 3$ Nine Lemma middle exactness: if `v₁ : B₁ →ₗ[R] C₁`, `v₂ : B₂ →ₗ[R] C₂`,
and `dA₂ : A₂ →ₗ[R] A₃` are surjective, `v₂ ∘ u₂ = 0`, `(u₃, v₃)` is exact at `B₃`, and
`(dB₁, dB₂)` is exact at `B₂`, then `(dC₁, dC₂)` is exact at `C₂`. -/
theorem exact_bottom_of_surjective_top
    (dA₂ : A₂ →ₗ[R] A₃) (dB₁ : B₁ →ₗ[R] B₂) (dB₂ : B₂ →ₗ[R] B₃)
    (dC₁ : C₁ →ₗ[R] C₂) (dC₂ : C₂ →ₗ[R] C₃)
    (u₂ : A₂ →ₗ[R] B₂) (u₃ : A₃ →ₗ[R] B₃)
    (v₁ : B₁ →ₗ[R] C₁) (v₂ : B₂ →ₗ[R] C₂) (v₃ : B₃ →ₗ[R] C₃)
    (hv₁ : Function.Surjective v₁) (hv₂ : Function.Surjective v₂) (hdA₂ : Function.Surjective dA₂)
    (hcol₂ : ∀ a₂ : A₂, v₂ (u₂ a₂) = 0) (hcol₃ : Function.Exact u₃ v₃)
    (hcomm_u₂ : ∀ a₂ : A₂, dB₂ (u₂ a₂) = u₃ (dA₂ a₂))
    (hcomm_v₁ : ∀ b₁ : B₁, dC₁ (v₁ b₁) = v₂ (dB₁ b₁))
    (hcomm_v₂ : ∀ b₂ : B₂, dC₂ (v₂ b₂) = v₃ (dB₂ b₂))
    (hexact_B₂ : Function.Exact dB₁ dB₂) :
    Function.Exact dC₁ dC₂ :=
  exact_bottom_of_exact dA₂ (0 : A₃ →ₗ[R] Unit) dB₁ dB₂ (0 : B₃ →ₗ[R] Unit) dC₁ dC₂ u₂ u₃
    (0 : Unit →ₗ[R] Unit) v₁ v₂ v₃ hv₁ hv₂ (fun _ _ _ ↦ Subsingleton.elim _ _) hcol₂ hcol₃
    hcomm_u₂ (fun _ ↦ rfl) hcomm_v₁ hcomm_v₂ (fun _ ↦ rfl)
    (fun a₃ ↦ ⟨fun _ ↦ hdA₂ a₃, fun _ ↦ rfl⟩) hexact_B₂

/-- Full $3 \times 3$ Nine Lemma for short exact rows: if `v₁, v₂, v₃` are surjective, `u₃` is
injective, `v₁ ∘ u₁ = 0`, `(u₂, v₂)` and `(u₃, v₃)` are exact, the top row is exact at `A₂` with
`dA₂` surjective, and `0 → B₁ → B₂ → B₃ → 0` is short exact, then `0 → C₁ → C₂ → C₃ → 0` is short
exact (`Function.Injective dC₁ ∧ Function.Exact dC₁ dC₂ ∧ Function.Surjective dC₂`). -/
theorem shortExact_bottom_of_nine_lemma
    (dA₁ : A₁ →ₗ[R] A₂) (dA₂ : A₂ →ₗ[R] A₃) (dB₁ : B₁ →ₗ[R] B₂) (dB₂ : B₂ →ₗ[R] B₃)
    (dC₁ : C₁ →ₗ[R] C₂) (dC₂ : C₂ →ₗ[R] C₃)
    (u₁ : A₁ →ₗ[R] B₁) (u₂ : A₂ →ₗ[R] B₂) (u₃ : A₃ →ₗ[R] B₃)
    (v₁ : B₁ →ₗ[R] C₁) (v₂ : B₂ →ₗ[R] C₂) (v₃ : B₃ →ₗ[R] C₃)
    (hv₁ : Function.Surjective v₁) (hv₂ : Function.Surjective v₂) (hv₃ : Function.Surjective v₃)
    (hu₃ : Function.Injective u₃) (hcol₁ : ∀ a₁ : A₁, v₁ (u₁ a₁) = 0)
    (hcol₂ : Function.Exact u₂ v₂) (hcol₃ : Function.Exact u₃ v₃)
    (hcomm_u₁ : ∀ a₁ : A₁, dB₁ (u₁ a₁) = u₂ (dA₁ a₁))
    (hcomm_u₂ : ∀ a₂ : A₂, dB₂ (u₂ a₂) = u₃ (dA₂ a₂))
    (hcomm_v₁ : ∀ b₁ : B₁, dC₁ (v₁ b₁) = v₂ (dB₁ b₁))
    (hcomm_v₂ : ∀ b₂ : B₂, dC₂ (v₂ b₂) = v₃ (dB₂ b₂))
    (hexact_A₂ : Function.Exact dA₁ dA₂) (hdA₂ : Function.Surjective dA₂)
    (hdB₁ : Function.Injective dB₁) (hexact_B₂ : Function.Exact dB₁ dB₂)
    (hdB₂ : Function.Surjective dB₂) :
    Function.Injective dC₁ ∧ Function.Exact dC₁ dC₂ ∧ Function.Surjective dC₂ :=
  ⟨injective_bottom_of_exact dA₁ dA₂ dB₁ dB₂ dC₁ u₁ u₂ u₃ v₁ v₂ hv₁ hu₃ hdB₁ hcol₁ hcol₂
      hcomm_u₁ hcomm_u₂ hcomm_v₁ (fun b₁ ↦ hexact_B₂.apply_apply_eq_zero b₁) hexact_A₂,
    exact_bottom_of_surjective_top dA₂ dB₁ dB₂ dC₁ dC₂ u₂ u₃ v₁ v₂ v₃ hv₁ hv₂ hdA₂
      (fun a₂ ↦ hcol₂.apply_apply_eq_zero a₂) hcol₃ hcomm_u₂ hcomm_v₁ hcomm_v₂ hexact_B₂,
    surjective_bottom_of_surjective_middle_and_column dB₂ dC₂ v₂ v₃ hdB₂ hv₃ hcomm_v₂⟩

-- Non-vacuity check for `PaperLib.LinearMap.shortExact_bottom_of_nine_lemma` on `[Nontrivial]`
-- `ℤ`-modules: reducing `0 → ℤ → ℤ × ℤ → ℤ → 0` along the non-split columns
-- `0 → ℤ --(×2)--> ℤ → ZMod 2 → 0` yields short exactness of
-- `0 → ZMod 2 → ZMod 2 × ZMod 2 → ZMod 2 → 0`.
example :
    Function.Injective (LinearMap.inl ℤ (ZMod 2) (ZMod 2)) ∧
      Function.Exact (LinearMap.inl ℤ (ZMod 2) (ZMod 2))
        (LinearMap.snd ℤ (ZMod 2) (ZMod 2)) ∧
      Function.Surjective (LinearMap.snd ℤ (ZMod 2) (ZMod 2)) := by
  let u : ℤ →ₗ[ℤ] ℤ := 2 • LinearMap.id
  let v : ℤ →ₗ[ℤ] ZMod 2 := (Int.castRingHom (ZMod 2)).toIntLinearMap
  have hv : Function.Surjective v := ZMod.intCast_surjective
  have hu : Function.Injective u := fun x y (h : (2 : ℤ) * x = 2 * y) ↦ by omega
  have hex : Function.Exact u v := fun x ↦ by
    change (x : ZMod 2) = 0 ↔ ∃ k : ℤ, (2 : ℤ) * k = x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩
  have hex_row : Function.Exact (LinearMap.inl ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ) :=
    fun ⟨x, y⟩ ↦ ⟨fun hy ↦ ⟨x, Prod.ext rfl hy.symm⟩, fun ⟨_, ha⟩ ↦ (Prod.mk.inj ha).2.symm⟩
  refine shortExact_bottom_of_nine_lemma
    (LinearMap.inl ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ)
    (LinearMap.inl ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ)
    (LinearMap.inl ℤ (ZMod 2) (ZMod 2)) (LinearMap.snd ℤ (ZMod 2) (ZMod 2))
    u (u.prodMap u) u v (v.prodMap v) v hv (hv.prodMap hv) hv hu
    (fun a ↦ hex.apply_apply_eq_zero a) ?_ hex (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) hex_row (fun y ↦ ⟨(0, y), rfl⟩)
    (fun _ _ h ↦ (Prod.mk.inj h).1) hex_row (fun y ↦ ⟨(0, y), rfl⟩)
  intro ⟨x, y⟩
  simp only [Prod.mk_eq_zero, LinearMap.prodMap_apply]
  refine ⟨fun ⟨hx, hy⟩ ↦ ?_, fun ⟨⟨a, b⟩, h⟩ ↦ ?_⟩
  · obtain ⟨a, ha⟩ := (hex x).mp hx
    obtain ⟨b, hb⟩ := (hex y).mp hy
    exact ⟨(a, b), Prod.ext ha hb⟩
  · exact ⟨(hex x).mpr ⟨a, (Prod.mk.inj h).1⟩, (hex y).mpr ⟨b, (Prod.mk.inj h).2⟩⟩

end NineLemmaChase

end LinearMap

/-! ### First Cohomology of a Linear Involution -/

namespace Module.End

section Definitions

variable {R M M₁ M₂ M₃ : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup M₃] [Module R M₃]

/-- The fixed (`+1`-eigenspace) `R`-submodule `ker (1 - σ) = {m ∈ M | σ m = m}` of a linear
endomorphism `σ : Module.End R M`. -/
@[expose] def involutionFixed (σ : Module.End R M) : Submodule R M := LinearMap.ker (1 - σ)

/-- Definitional expansion of `PaperLib.Module.End.involutionFixed`. -/
theorem involutionFixed_def (σ : Module.End R M) : involutionFixed σ = LinearMap.ker (1 - σ) := rfl

/-- Characterization of membership in `PaperLib.Module.End.involutionFixed`. -/
@[simp, grind =]
theorem mem_involutionFixed {σ : Module.End R M} {m : M} : m ∈ involutionFixed σ ↔ σ m = m := by
  rw [involutionFixed, LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero,
    eq_comm]

/-- Identification of `involutionFixed σ` with `LinearMap.ker (σ - 1)`. -/
theorem involutionFixed_eq_ker_sub_one (σ : Module.End R M) :
    involutionFixed σ = LinearMap.ker (σ - 1) := by
  ext m
  simp [LinearMap.mem_ker, sub_eq_zero]

/-- The anti-fixed (`-1`-eigenspace) `R`-submodule `ker (1 + σ) = {m ∈ M | σ m = -m}` of
`σ : Module.End R M`. -/
@[expose] def involutionAntiFixed (σ : Module.End R M) : Submodule R M := LinearMap.ker (1 + σ)

/-- Definitional expansion of `PaperLib.Module.End.involutionAntiFixed`. -/
theorem involutionAntiFixed_def (σ : Module.End R M) :
    involutionAntiFixed σ = LinearMap.ker (1 + σ) := rfl

/-- Characterization of membership in `PaperLib.Module.End.involutionAntiFixed`. -/
@[simp, grind =]
theorem mem_involutionAntiFixed {σ : Module.End R M} {m : M} :
    m ∈ involutionAntiFixed σ ↔ σ m = -m := by
  rw [involutionAntiFixed, LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self,
    add_eq_zero_iff_eq_neg']

/-- Identification of `involutionAntiFixed σ` with `LinearMap.ker (σ + 1)`. -/
theorem involutionAntiFixed_eq_ker_add_one (σ : Module.End R M) :
    involutionAntiFixed σ = LinearMap.ker (σ + 1) := by
  rw [involutionAntiFixed, add_comm]

private lemma apply_apply_of_mul_self_eq_one {σ : Module.End R M} (hσ : σ * σ = 1) (m : M) :
    σ (σ m) = m := by
  simpa only [mul_apply_eq_comp, one_apply_eq_self] using LinearMap.congr_fun hσ m

/-- If `σ * σ = 1`, then `m + σ m ∈ involutionFixed σ` for every `m : M`. -/
theorem add_apply_mem_involutionFixed {σ : Module.End R M} (hσ : σ * σ = 1) (m : M) :
    m + σ m ∈ involutionFixed σ := by
  rw [mem_involutionFixed, map_add, apply_apply_of_mul_self_eq_one hσ, add_comm]

/-- If `σ * σ = 1`, then `m - σ m ∈ involutionAntiFixed σ` for every `m : M`. -/
theorem sub_apply_mem_involutionAntiFixed {σ : Module.End R M} (hσ : σ * σ = 1) (m : M) :
    m - σ m ∈ involutionAntiFixed σ := by
  rw [mem_involutionAntiFixed, map_sub, apply_apply_of_mul_self_eq_one hσ, neg_sub]

/-- The `R`-linear coboundary operator `1 - σ : M →ₗ[R] involutionAntiFixed σ` sending `m` to
`m - σ m` when `σ * σ = 1`. -/
def oneSubToAntiFixed (σ : Module.End R M) (hσ : σ * σ = 1) :
    M →ₗ[R] involutionAntiFixed σ where
  toFun m := ⟨m - σ m, sub_apply_mem_involutionAntiFixed hσ m⟩
  map_add' x y := Subtype.ext (by simp only [Submodule.coe_add, map_add]; abel)
  map_smul' r x := Subtype.ext (by simp [smul_sub])

/-- Definitional formula for `PaperLib.Module.End.oneSubToAntiFixed`. -/
theorem oneSubToAntiFixed_def (σ : Module.End R M) (hσ : σ * σ = 1) (m : M) :
    oneSubToAntiFixed σ hσ m = ⟨m - σ m, sub_apply_mem_involutionAntiFixed hσ m⟩ := by
  rfl

/-- Compatibility of `oneSubToAntiFixed` with the subtype inclusion of `involutionAntiFixed σ`. -/
theorem subtype_comp_oneSubToAntiFixed (σ : Module.End R M) (hσ : σ * σ = 1) :
    (involutionAntiFixed σ).subtype ∘ₗ oneSubToAntiFixed σ hσ = 1 - σ := by
  ext m
  rfl

/-- Underlying value of `PaperLib.Module.End.oneSubToAntiFixed σ hσ m` in `M`. -/
@[simp, grind =]
theorem coe_oneSubToAntiFixed_apply (σ : Module.End R M) (hσ : σ * σ = 1) (m : M) :
    (oneSubToAntiFixed σ hσ m : M) = m - σ m := by
  rfl

/-- The kernel of `oneSubToAntiFixed σ hσ` is the fixed submodule `involutionFixed σ`. -/
@[simp]
theorem ker_oneSubToAntiFixed {σ : Module.End R M} (hσ : σ * σ = 1) :
    LinearMap.ker (oneSubToAntiFixed σ hσ) = involutionFixed σ := by
  ext m
  rw [LinearMap.mem_ker, Subtype.ext_iff, coe_oneSubToAntiFixed_apply, Submodule.coe_zero,
    sub_eq_zero, eq_comm, mem_involutionFixed]

/-- The coboundary `R`-submodule `((1 - σ)(M)) ∩ ker (1 + σ)` inside `involutionAntiFixed σ`. -/
@[expose] def involutionCoboundary (σ : Module.End R M) : Submodule R (involutionAntiFixed σ) :=
  (LinearMap.range (1 - σ)).comap (involutionAntiFixed σ).subtype

/-- Definitional expansion of `PaperLib.Module.End.involutionCoboundary`. -/
theorem involutionCoboundary_def (σ : Module.End R M) :
    involutionCoboundary σ = (LinearMap.range (1 - σ)).comap (involutionAntiFixed σ).subtype := rfl

/-- Membership characterization for `PaperLib.Module.End.involutionCoboundary`. -/
@[grind =]
theorem mem_involutionCoboundary_iff {σ : Module.End R M} {x : involutionAntiFixed σ} :
    x ∈ involutionCoboundary σ ↔ ∃ m : M, m - σ m = (x : M) := by
  simp [involutionCoboundary, LinearMap.mem_range]

/-- When `σ * σ = 1`, the range of `oneSubToAntiFixed σ hσ` equals `involutionCoboundary σ`. -/
@[simp]
theorem range_oneSubToAntiFixed {σ : Module.End R M} (hσ : σ * σ = 1) :
    LinearMap.range (oneSubToAntiFixed σ hσ) = involutionCoboundary σ := by
  ext x
  simp [mem_involutionCoboundary_iff, LinearMap.mem_range, Subtype.ext_iff]

/-- Every `x : involutionAntiFixed σ` satisfies `2 • x ∈ involutionCoboundary σ`. -/
theorem two_nsmul_mem_involutionCoboundary (σ : Module.End R M) (x : involutionAntiFixed σ) :
    2 • x ∈ involutionCoboundary σ := by
  rw [mem_involutionCoboundary_iff]
  exact ⟨(x : M), by
    rw [mem_involutionAntiFixed.mp x.2, sub_neg_eq_add, ← two_nsmul, Submodule.coe_smul_of_tower]⟩

/-- First cohomology group `H¹(⟨σ⟩, M) = involutionAntiFixed σ ⧸ involutionCoboundary σ` of a
linear involution `σ : Module.End R M`. -/
@[expose] def InvolutionH1 (σ : Module.End R M) : Type _ :=
  involutionAntiFixed σ ⧸ involutionCoboundary σ

/-- Definitional expansion of `PaperLib.Module.End.InvolutionH1`. -/
theorem involutionH1_def (σ : Module.End R M) :
    InvolutionH1 σ = (involutionAntiFixed σ ⧸ involutionCoboundary σ) := rfl

/-- Canonical additive commutative group structure on `InvolutionH1 σ`. -/
instance InvolutionH1.instAddCommGroup (σ : Module.End R M) :
    AddCommGroup (InvolutionH1 σ) :=
  inferInstanceAs (AddCommGroup (involutionAntiFixed σ ⧸ involutionCoboundary σ))

/-- Canonical quotient homomorphism from `involutionAntiFixed σ` onto `InvolutionH1 σ`. -/
@[expose] def InvolutionH1.mk (σ : Module.End R M) : involutionAntiFixed σ →+ InvolutionH1 σ :=
  (involutionCoboundary σ).mkQ.toAddMonoidHom

/-- Definitional expansion of `PaperLib.Module.End.InvolutionH1.mk`. -/
theorem InvolutionH1.mk_def (σ : Module.End R M) :
    InvolutionH1.mk σ = (involutionCoboundary σ).mkQ.toAddMonoidHom := rfl

/-- `InvolutionH1.mk σ` is surjective. -/
theorem InvolutionH1.mk_surjective (σ : Module.End R M) : Function.Surjective (InvolutionH1.mk σ) :=
  Submodule.Quotient.mk_surjective (involutionCoboundary σ)

/-- An anti-fixed element represents `0` in `InvolutionH1 σ` iff it lies in
`involutionCoboundary σ`. -/
@[simp, grind =]
theorem InvolutionH1.mk_eq_zero_iff {σ : Module.End R M} {x : involutionAntiFixed σ} :
    InvolutionH1.mk σ x = 0 ↔ x ∈ involutionCoboundary σ :=
  Submodule.Quotient.mk_eq_zero (involutionCoboundary σ)

/-- Two anti-fixed elements represent the same class in `InvolutionH1 σ` iff their difference is a
coboundary in `involutionCoboundary σ`. -/
theorem InvolutionH1.mk_eq_mk_iff {σ : Module.End R M} {x y : involutionAntiFixed σ} :
    InvolutionH1.mk σ x = InvolutionH1.mk σ y ↔ x - y ∈ involutionCoboundary σ := by
  rw [← sub_eq_zero, ← map_sub, InvolutionH1.mk_eq_zero_iff]

/-- Every element of `InvolutionH1 σ` is `2`-torsion (`2 • z = 0`). -/
@[simp]
theorem InvolutionH1.two_nsmul (σ : Module.End R M) (z : InvolutionH1 σ) : 2 • z = 0 := by
  obtain ⟨x, rfl⟩ := InvolutionH1.mk_surjective σ z
  rw [← map_nsmul, InvolutionH1.mk_eq_zero_iff]
  exact two_nsmul_mem_involutionCoboundary σ x

/-- Every element of `InvolutionH1 σ` satisfies `z + z = 0`. -/
@[simp]
theorem InvolutionH1.add_self (σ : Module.End R M) (z : InvolutionH1 σ) : z + z = 0 := by
  have h := InvolutionH1.two_nsmul σ z
  rwa [two_smul] at h

/-- Every element of `InvolutionH1 σ` is its own additive inverse (`-z = z`). -/
@[simp]
theorem InvolutionH1.neg_eq_self (σ : Module.End R M) (z : InvolutionH1 σ) : -z = z :=
  neg_eq_iff_add_eq_zero.mpr (InvolutionH1.add_self σ z)

/-- Canonical `ZMod 2`-vector space structure on `InvolutionH1 σ` induced by `2 • z = 0`. -/
instance InvolutionH1.instModuleZModTwo (σ : Module.End R M) : Module (ZMod 2) (InvolutionH1 σ) :=
  AddCommGroup.zmodModule (InvolutionH1.two_nsmul σ)

/-- Restriction of an equivariant `R`-linear map `f : M₁ →ₗ[R] M₂` (`σ₂ ∘ₗ f = f ∘ₗ σ₁`) to the
anti-fixed submodules. -/
def involutionAntiFixedMap (σ₁ : Module.End R M₁) (σ₂ : Module.End R M₂) (f : M₁ →ₗ[R] M₂)
    (hf : σ₂ ∘ₗ f = f ∘ₗ σ₁) : involutionAntiFixed σ₁ →ₗ[R] involutionAntiFixed σ₂ where
  toFun x := ⟨f (x : M₁), by
    have hfx : σ₂ (f (x : M₁)) = f (σ₁ (x : M₁)) := LinearMap.congr_fun hf (x : M₁)
    rw [mem_involutionAntiFixed, hfx, mem_involutionAntiFixed.mp x.2, map_neg]⟩
  map_add' x y := Subtype.ext (map_add f (x : M₁) (y : M₁))
  map_smul' r x := Subtype.ext (map_smul f r (x : M₁))

/-- Definitional formula for the underlying value of
`PaperLib.Module.End.involutionAntiFixedMap`. -/
@[simp, grind =]
theorem coe_involutionAntiFixedMap_apply (σ₁ : Module.End R M₁) (σ₂ : Module.End R M₂)
    (f : M₁ →ₗ[R] M₂) (hf : σ₂ ∘ₗ f = f ∘ₗ σ₁) (x : involutionAntiFixed σ₁) :
    (involutionAntiFixedMap σ₁ σ₂ f hf x : M₂) = f (x : M₁) := by
  rfl

private lemma involutionAntiFixedMap_mem_coboundary (σ₁ : Module.End R M₁) (σ₂ : Module.End R M₂)
    (f : M₁ →ₗ[R] M₂) (hf : σ₂ ∘ₗ f = f ∘ₗ σ₁) {x : involutionAntiFixed σ₁}
    (hx : x ∈ involutionCoboundary σ₁) :
    involutionAntiFixedMap σ₁ σ₂ f hf x ∈ involutionCoboundary σ₂ := by
  rw [mem_involutionCoboundary_iff] at hx ⊢
  rcases hx with ⟨m, hm⟩
  have hfm : σ₂ (f m) = f (σ₁ m) := LinearMap.congr_fun hf m
  exact ⟨f m, by rw [coe_involutionAntiFixedMap_apply, ← hm, map_sub, hfm]⟩

/-- Covariant `ZMod 2`-linear pushforward `InvolutionH1 σ₁ →ₗ[ZMod 2] InvolutionH1 σ₂` induced by
an equivariant `R`-linear map `f : M₁ →ₗ[R] M₂` (`σ₂ ∘ₗ f = f ∘ₗ σ₁`). -/
def involutionH1Map (σ₁ : Module.End R M₁) (σ₂ : Module.End R M₂) (f : M₁ →ₗ[R] M₂)
    (hf : σ₂ ∘ₗ f = f ∘ₗ σ₁) : InvolutionH1 σ₁ →ₗ[ZMod 2] InvolutionH1 σ₂ :=
  let φ : InvolutionH1 σ₁ →+ InvolutionH1 σ₂ :=
    (Submodule.mapQ (involutionCoboundary σ₁) (involutionCoboundary σ₂)
      (involutionAntiFixedMap σ₁ σ₂ f hf)
      (fun _ hx ↦ involutionAntiFixedMap_mem_coboundary σ₁ σ₂ f hf hx)).toAddMonoidHom
  φ.toZModLinearMap 2

/-- Evaluation of `PaperLib.Module.End.involutionH1Map` on `InvolutionH1.mk σ₁ x`. -/
@[simp, grind =]
theorem involutionH1Map_mk (σ₁ : Module.End R M₁) (σ₂ : Module.End R M₂) (f : M₁ →ₗ[R] M₂)
    (hf : σ₂ ∘ₗ f = f ∘ₗ σ₁) (x : involutionAntiFixed σ₁) :
    involutionH1Map σ₁ σ₂ f hf (InvolutionH1.mk σ₁ x) =
      InvolutionH1.mk σ₂ (involutionAntiFixedMap σ₁ σ₂ f hf x) := by
  rfl

/-- Functorial identity law for `PaperLib.Module.End.involutionH1Map`. -/
@[simp]
theorem involutionH1Map_id (σ : Module.End R M) :
    involutionH1Map σ σ LinearMap.id rfl = LinearMap.id := by
  ext z
  obtain ⟨x, rfl⟩ := InvolutionH1.mk_surjective σ z
  rfl

/-- Functorial composition law for `PaperLib.Module.End.involutionH1Map`. -/
@[simp]
theorem involutionH1Map_comp (σ₁ : Module.End R M₁) (σ₂ : Module.End R M₂)
    (σ₃ : Module.End R M₃) (f : M₁ →ₗ[R] M₂) (hf : σ₂ ∘ₗ f = f ∘ₗ σ₁)
    (g : M₂ →ₗ[R] M₃) (hg : σ₃ ∘ₗ g = g ∘ₗ σ₂) :
    (involutionH1Map σ₂ σ₃ g hg).comp (involutionH1Map σ₁ σ₂ f hf) =
      involutionH1Map σ₁ σ₃ (g ∘ₗ f)
        (by rw [← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, hf, LinearMap.comp_assoc]) := by
  ext z
  obtain ⟨x, rfl⟩ := InvolutionH1.mk_surjective σ₁ z
  rfl

/-- `ZMod 2`-linear isomorphism `InvolutionH1 σ₁ ≃ₗ[ZMod 2] InvolutionH1 σ₂` induced by an
equivariant `R`-linear equivalence `e : M₁ ≃ₗ[R] M₂`. -/
def involutionH1Congr (σ₁ : Module.End R M₁) (σ₂ : Module.End R M₂) (e : M₁ ≃ₗ[R] M₂)
    (he : σ₂ ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ σ₁) :
    InvolutionH1 σ₁ ≃ₗ[ZMod 2] InvolutionH1 σ₂ :=
  have he_symm : σ₁ ∘ₗ e.symm.toLinearMap = e.symm.toLinearMap ∘ₗ σ₂ := by
    ext y
    apply e.injective
    simpa using (LinearMap.congr_fun he (e.symm y)).symm
  { toLinearMap := involutionH1Map σ₁ σ₂ e.toLinearMap he
    invFun := involutionH1Map σ₂ σ₁ e.symm.toLinearMap he_symm
    left_inv := fun z ↦ by
      obtain ⟨x, rfl⟩ := InvolutionH1.mk_surjective σ₁ z
      exact congrArg (InvolutionH1.mk σ₁) (Subtype.ext (e.symm_apply_apply (x : M₁)))
    right_inv := fun z ↦ by
      obtain ⟨x, rfl⟩ := InvolutionH1.mk_surjective σ₂ z
      exact congrArg (InvolutionH1.mk σ₂) (Subtype.ext (e.apply_symm_apply (x : M₂))) }

/-- Forward evaluation of `PaperLib.Module.End.involutionH1Congr` on `InvolutionH1.mk`. -/
@[simp, grind =]
theorem involutionH1Congr_mk (σ₁ : Module.End R M₁) (σ₂ : Module.End R M₂) (e : M₁ ≃ₗ[R] M₂)
    (he : σ₂ ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ σ₁) (x : involutionAntiFixed σ₁) :
    involutionH1Congr σ₁ σ₂ e he (InvolutionH1.mk σ₁ x) =
      InvolutionH1.mk σ₂ (involutionAntiFixedMap σ₁ σ₂ e.toLinearMap he x) := by
  rfl

/-- Inverse evaluation of `PaperLib.Module.End.involutionH1Congr` on `InvolutionH1.mk`. -/
@[simp, grind =]
theorem involutionH1Congr_symm_mk (σ₁ : Module.End R M₁) (σ₂ : Module.End R M₂)
    (e : M₁ ≃ₗ[R] M₂) (he : σ₂ ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ σ₁)
    (y : involutionAntiFixed σ₂) :
    (involutionH1Congr σ₁ σ₂ e he).symm (InvolutionH1.mk σ₂ y) =
      InvolutionH1.mk σ₁ ⟨e.symm (y : M₂), by
        rw [mem_involutionAntiFixed]
        apply e.injective
        simpa [mem_involutionAntiFixed.mp y.2] using
          (LinearMap.congr_fun he (e.symm (y : M₂))).symm⟩ := by
  rfl

/-- Reflexivity law for `PaperLib.Module.End.involutionH1Congr`. -/
@[simp]
theorem involutionH1Congr_refl (σ : Module.End R M) :
    involutionH1Congr σ σ (LinearEquiv.refl R M) rfl =
      LinearEquiv.refl (ZMod 2) (InvolutionH1 σ) := by
  ext z
  obtain ⟨x, rfl⟩ := InvolutionH1.mk_surjective σ z
  rfl

/-- Transitivity law for `PaperLib.Module.End.involutionH1Congr`. -/
@[simp]
theorem involutionH1Congr_trans (σ₁ : Module.End R M₁) (σ₂ : Module.End R M₂)
    (σ₃ : Module.End R M₃) (e₁ : M₁ ≃ₗ[R] M₂)
    (he₁ : σ₂ ∘ₗ e₁.toLinearMap = e₁.toLinearMap ∘ₗ σ₁)
    (e₂ : M₂ ≃ₗ[R] M₃) (he₂ : σ₃ ∘ₗ e₂.toLinearMap = e₂.toLinearMap ∘ₗ σ₂) :
    (involutionH1Congr σ₁ σ₂ e₁ he₁).trans (involutionH1Congr σ₂ σ₃ e₂ he₂) =
      involutionH1Congr σ₁ σ₃ (e₁.trans e₂) (by
        ext x
        simpa using (LinearMap.congr_fun he₂ (e₁ x)).trans
          (congrArg e₂ (LinearMap.congr_fun he₁ x))) := by
  ext z
  obtain ⟨x, rfl⟩ := InvolutionH1.mk_surjective σ₁ z
  rfl

/-- When `2` is a unit in `R`, every anti-fixed element is a coboundary
(`involutionCoboundary σ = ⊤`). -/
theorem involutionCoboundary_eq_top_of_isUnit_two (σ : Module.End R M) (h2 : IsUnit (2 : R)) :
    involutionCoboundary σ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨u, hu⟩ := h2
  have hx : (2 : R) • ((↑u⁻¹ : R) • x) = x := by
    rw [← mul_smul, ← hu, Units.mul_inv, one_smul]
  rw [← hx, two_smul, ← two_nsmul]
  exact two_nsmul_mem_involutionCoboundary σ ((↑u⁻¹ : R) • x)

/-- When `σ * σ = 1` and `2` is a unit in `R`, `oneSubToAntiFixed σ hσ` is surjective. -/
theorem surjective_oneSubToAntiFixed_of_isUnit_two {σ : Module.End R M} (hσ : σ * σ = 1)
    (h2 : IsUnit (2 : R)) : Function.Surjective (oneSubToAntiFixed σ hσ) := by
  rw [← LinearMap.range_eq_top, range_oneSubToAntiFixed hσ]
  exact involutionCoboundary_eq_top_of_isUnit_two σ h2

/-- When `2` is a unit in `R`, the first involution cohomology `InvolutionH1 σ` vanishes. -/
theorem subsingleton_involutionH1_of_isUnit_two (σ : Module.End R M) (h2 : IsUnit (2 : R)) :
    Subsingleton (InvolutionH1 σ) := by
  change Subsingleton (involutionAntiFixed σ ⧸ involutionCoboundary σ)
  rw [Submodule.Quotient.subsingleton_iff]
  exact involutionCoboundary_eq_top_of_isUnit_two σ h2

/-- Fixed/anti-fixed submodule product decomposition
`M ≃ₗ[R] involutionFixed σ × involutionAntiFixed σ` when `2` is invertible in `R` and `σ * σ = 1`,
bridging `PaperLib.Algebra.CharP.Two`. -/
def involutionFixedAntiFixedEquiv {σ : Module.End R M} (hσ : σ * σ = 1) [Invertible (2 : R)] :
    M ≃ₗ[R] involutionFixed σ × involutionAntiFixed σ :=
  have hsq : σ ^ 2 = 1 := by rwa [sq]
  (involutionEigenspaceEquiv hsq).trans
    ((LinearEquiv.ofEq _ _ (involutionFixed_eq_ker_sub_one σ).symm).prodCongr
      (LinearEquiv.ofEq _ _ (involutionAntiFixed_eq_ker_add_one σ).symm))

/-- Definitional expansion of `PaperLib.Module.End.involutionFixedAntiFixedEquiv`. -/
theorem involutionFixedAntiFixedEquiv_def {σ : Module.End R M} (hσ : σ * σ = 1)
    [Invertible (2 : R)] :
    involutionFixedAntiFixedEquiv hσ =
      (involutionEigenspaceEquiv (show σ ^ 2 = 1 by rwa [sq])).trans
        ((LinearEquiv.ofEq _ _ (involutionFixed_eq_ker_sub_one σ).symm).prodCongr
          (LinearEquiv.ofEq _ _ (involutionAntiFixed_eq_ker_add_one σ).symm)) := by
  rfl

/-- Underlying fixed-submodule component of
`PaperLib.Module.End.involutionFixedAntiFixedEquiv`. -/
@[simp, grind =]
theorem coe_fst_involutionFixedAntiFixedEquiv {σ : Module.End R M} (hσ : σ * σ = 1)
    [Invertible (2 : R)] (x : M) :
    ((involutionFixedAntiFixedEquiv hσ x).1 : M) = evenProj σ x := by
  rfl

/-- Underlying anti-fixed-submodule component of
`PaperLib.Module.End.involutionFixedAntiFixedEquiv`. -/
@[simp, grind =]
theorem coe_snd_involutionFixedAntiFixedEquiv {σ : Module.End R M} (hσ : σ * σ = 1)
    [Invertible (2 : R)] (x : M) :
    ((involutionFixedAntiFixedEquiv hσ x).2 : M) = oddProj σ x := by
  rfl

/-- Inverse evaluation of `PaperLib.Module.End.involutionFixedAntiFixedEquiv`, summing both
components. -/
@[simp, grind =]
theorem involutionFixedAntiFixedEquiv_symm_apply {σ : Module.End R M} (hσ : σ * σ = 1)
    [Invertible (2 : R)] (p : involutionFixed σ × involutionAntiFixed σ) :
    (involutionFixedAntiFixedEquiv hσ).symm p = (p.1 : M) + (p.2 : M) := by
  rfl

/-- Finite `ZMod 2`-basis isomorphism `InvolutionH1 σ ≃ₗ[ZMod 2] (Fin d → ZMod 2)` where
`d = Module.finrank (ZMod 2) (InvolutionH1 σ)`, guarded by
`[Module.Finite (ZMod 2) (InvolutionH1 σ)]`. -/
noncomputable def involutionH1EquivFinZModTwo (σ : Module.End R M)
    [Module.Finite (ZMod 2) (InvolutionH1 σ)] :
    InvolutionH1 σ ≃ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) (InvolutionH1 σ)) → ZMod 2) :=
  (Module.finBasis (ZMod 2) (InvolutionH1 σ)).equivFun

/-- Definitional expansion of `PaperLib.Module.End.involutionH1EquivFinZModTwo`. -/
theorem involutionH1EquivFinZModTwo_def (σ : Module.End R M)
    [Module.Finite (ZMod 2) (InvolutionH1 σ)] :
    involutionH1EquivFinZModTwo σ = (Module.finBasis (ZMod 2) (InvolutionH1 σ)).equivFun := by
  rfl

/-- For finite-dimensional `InvolutionH1 σ`, its cardinality equals
`2 ^ Module.finrank (ZMod 2) (InvolutionH1 σ)`. -/
theorem natCard_involutionH1_eq_two_pow_finrank (σ : Module.End R M)
    [Module.Finite (ZMod 2) (InvolutionH1 σ)] :
    Nat.card (InvolutionH1 σ) = 2 ^ Module.finrank (ZMod 2) (InvolutionH1 σ) := by
  rw [Nat.card_congr (involutionH1EquivFinZModTwo σ).toEquiv]
  simp

end Definitions

section SeparationWitnesses

/-- Explicit `ZMod 2`-linear equivalence `InvolutionH1 (-1 : Module.End ℤ ℤ) ≃ₗ[ZMod 2] ZMod 2`:
every integer is anti-fixed under `-1`, while `(1 - (-1)) ℤ = 2ℤ`. -/
def involutionH1NegOneIntEquiv : InvolutionH1 (-1 : Module.End ℤ ℤ) ≃ₗ[ZMod 2] ZMod 2 :=
  let anti := involutionAntiFixed (-1 : Module.End ℤ ℤ)
  let cob := involutionCoboundary (-1 : Module.End ℤ ℤ)
  let desc : InvolutionH1 (-1 : Module.End ℤ ℤ) →+ ZMod 2 :=
    QuotientAddGroup.lift cob.toAddSubgroup
      ((Int.castAddHom (ZMod 2)).comp anti.subtype.toAddMonoidHom) (by
        intro x hx
        rw [Submodule.mem_toAddSubgroup, mem_involutionCoboundary_iff] at hx
        rcases hx with ⟨m, hm⟩
        change ((x : ℤ) : ZMod 2) = 0
        have hx2 : (x : ℤ) = 2 * m := by
          have hm' : m - -m = (x : ℤ) := hm
          omega
        have h2 : (2 : ZMod 2) = 0 := rfl
        rw [hx2, Int.cast_mul, Int.cast_ofNat, h2, zero_mul])
  let liftBit : ZMod 2 → anti := fun c ↦ ⟨(c.val : ℤ), by rw [mem_involutionAntiFixed]; rfl⟩
  { toFun := desc
    map_add' := desc.map_add
    map_smul' := ZMod.map_smul desc
    invFun := fun c ↦ InvolutionH1.mk (-1 : Module.End ℤ ℤ) (liftBit c)
    left_inv := fun z ↦ by
      obtain ⟨⟨n, hn⟩, rfl⟩ := InvolutionH1.mk_surjective (-1 : Module.End ℤ ℤ) z
      change InvolutionH1.mk (-1 : Module.End ℤ ℤ) (liftBit (n : ZMod 2)) =
        InvolutionH1.mk (-1 : Module.End ℤ ℤ) ⟨n, hn⟩
      rw [InvolutionH1.mk_eq_mk_iff, mem_involutionCoboundary_iff]
      have hdvd : ((2 : ℕ) : ℤ) ∣ ((n : ZMod 2).val : ℤ) - n := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp
      rcases hdvd with ⟨k, hk⟩
      exact ⟨k, by change k - -k = ((n : ZMod 2).val : ℤ) - n; omega⟩
    right_inv := fun c ↦ by
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c with rfl | rfl <;> rfl }

/-- Forward evaluation of `PaperLib.Module.End.involutionH1NegOneIntEquiv` on
`InvolutionH1.mk`. -/
@[simp, grind =]
theorem involutionH1NegOneIntEquiv_mk (x : involutionAntiFixed (-1 : Module.End ℤ ℤ)) :
    involutionH1NegOneIntEquiv (InvolutionH1.mk (-1 : Module.End ℤ ℤ) x) =
      ((x : ℤ) : ZMod 2) := by
  rfl

/-- Inverse evaluation of `PaperLib.Module.End.involutionH1NegOneIntEquiv`. -/
@[simp, grind =]
theorem involutionH1NegOneIntEquiv_symm_apply (c : ZMod 2) :
    involutionH1NegOneIntEquiv.symm c =
      InvolutionH1.mk (-1 : Module.End ℤ ℤ)
        ⟨(c.val : ℤ), by rw [mem_involutionAntiFixed]; rfl⟩ := by
  rfl

/-- `InvolutionH1 (-1 : Module.End ℤ ℤ)` is nontrivial, showing sharpness of `IsUnit (2 : R)` in
`PaperLib.Module.End.subsingleton_involutionH1_of_isUnit_two`. -/
theorem nontrivial_involutionH1_neg_one_int :
    Nontrivial (InvolutionH1 (-1 : Module.End ℤ ℤ)) :=
  involutionH1NegOneIntEquiv.toEquiv.nontrivial

/-- `InvolutionH1 (-1 : Module.End ℤ ℤ)` is a finite `ZMod 2`-module of `finrank` equal to `1`. -/
instance instFiniteInvolutionH1NegOneInt :
    Module.Finite (ZMod 2) (InvolutionH1 (-1 : Module.End ℤ ℤ)) :=
  Module.Finite.equiv involutionH1NegOneIntEquiv.symm

/-- The `ZMod 2`-dimension of `InvolutionH1 (-1 : Module.End ℤ ℤ)` equals `1`. -/
theorem finrank_involutionH1_neg_one_int :
    Module.finrank (ZMod 2) (InvolutionH1 (-1 : Module.End ℤ ℤ)) = 1 := by
  rw [involutionH1NegOneIntEquiv.finrank_eq, Module.finrank_self]

/-- Shapiro-type vanishing for the coordinate-swap involution `Module.End.swapProd R` on
`R × R` over any ring `R` (in particular `R = ℤ`): every anti-fixed pair `(x, -x)` equals
`(1 - swapProd R) (x, 0)`, so `InvolutionH1 (swapProd R)` is a `Subsingleton`. -/
instance subsingleton_involutionH1_swapProd (R : Type*) [Ring R] :
    Subsingleton (InvolutionH1 (swapProd R)) := by
  change Subsingleton
    (involutionAntiFixed (swapProd R) ⧸
      involutionCoboundary (swapProd R))
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  rintro ⟨⟨a, b⟩, hab⟩ _
  rw [mem_involutionAntiFixed] at hab
  have hb : b = -a := (Prod.mk.inj hab).1
  rw [mem_involutionCoboundary_iff]
  exact ⟨(a, 0), by ext <;> simp [hb]⟩

end SeparationWitnesses

end Module.End

end PaperLib

end
