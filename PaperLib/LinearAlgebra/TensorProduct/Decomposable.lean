module

public import TauCeti.LinearAlgebra.TensorProduct.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Symmetric

/-!
# Decomposable Binary Tensors and Symplectic Alternating Lines

This module develops decomposable binary tensors, two-dimensional tensor-rank dichotomy criteria,
symplectic dual equivalences on `Fin 2`-bases, and characteristic-free alternating submodules of
tensor squares on top of `TauCeti.LinearAlgebra.TensorProduct.Basic` and
`TauCeti.LinearAlgebra.TensorProduct.Symmetric`:

1. **Decomposable binary tensors over commutative semirings**:
   `TensorProduct.IsDecomposable` characterizing pure binary tensors `m ⊗ₜ n`, closure under zero,
   scalar multiplication, `TensorProduct.map`, `TensorProduct.congr`, and `TensorProduct.comm`, and
   indecomposability of the rank-two diagonal sum `b₀ 0 ⊗ₜ b₁ 0 + b₀ 1 ⊗ₜ b₁ 1` over any
   nontrivial commutative semiring.
2. **Two-dimensional rank dichotomy and induced dual-to-primal equivalence**:
   Over a field `K` with `finrank K V₀ = 2`, a nonzero tensor `χ : V₀ ⊗[K] V₁` is indecomposable
   if and only if `LinearMap.tensorComponent.flip (TensorProduct.comm K V₀ V₁ χ)` is injective
   (and bijective when `finrank K V₁ = 2`), packaged as `TensorProduct.indecomposableEquiv`.
3. **Symplectic dual equivalence and characteristic-free alternating submodules**:
   `Module.Basis.symplecticDualEquiv` associated to a `Fin 2`-basis, the characteristic-free
   `TensorProduct.alternatingSubmodule` spanned by `x ⊗ₜ y - y ⊗ₜ x` and bridged to
   `TauCeti.antisymmetricTensors` when `2` is invertible, determinant basis expansion, and
   `TensorProduct.map_symplecticDualEquiv_indecomposableEquiv_symm_span_eq` carrying `K ∙ χ` onto
   `TensorProduct.alternatingSubmodule K (Module.Dual K V₀)`, together with `[Nontrivial]`
   positive and negative witnesses on `(R × R) ⊗[R] (R × R)`.

## Main declarations

* `TensorProduct.IsDecomposable`: predicate that `z : M ⊗[R] N` is a pure tensor `m ⊗ₜ n`.
* `TensorProduct.not_isDecomposable_iff_injective_tensorComponent_comm`,
  `TensorProduct.bijective_tensorComponent_comm_iff_not_isDecomposable`,
  `TensorProduct.indecomposableEquiv`: two-dimensional rank dichotomy and `Dual K V₀ ≃ₗ[K] V₁`.
* `Module.Basis.symplecticDualEquiv`: standard `Fin 2` symplectic equivalence
  `V₀ ≃ₗ[R] Dual R V₀`.
* `TensorProduct.alternatingSubmodule`,
  `TensorProduct.alternatingSubmodule_eq_antisymmetricTensors`:
  characteristic-free alternating submodule of `W ⊗[R] W` and its bridge to
  `TauCeti.antisymmetricTensors` when `2` is invertible.
* `TensorProduct.map_symplecticDualEquiv_indecomposableEquiv_symm_span_eq`: symplectic-contraction
  transport of `K ∙ χ` onto `TensorProduct.alternatingSubmodule K (Module.Dual K V₀)`.
-/

public section

open scoped TensorProduct

namespace TensorProduct

section DecomposableSemiring

variable (R : Type*) [CommSemiring R]
  {M N M' N' : Type*} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid M'] [AddCommMonoid N']
  [Module R M] [Module R N] [Module R M'] [Module R N']

/-- Over a commutative semiring `R`, a binary tensor `z : M ⊗[R] N` is decomposable (a pure tensor)
if `m ⊗ₜ[R] n = z` for some `m : M` and `n : N`. -/
def IsDecomposable (z : M ⊗[R] N) : Prop :=
  ∃ m n, m ⊗ₜ[R] n = z

/-- Definitional unfolding of `TensorProduct.IsDecomposable` as `∃ m n, m ⊗ₜ[R] n = z`. -/
theorem isDecomposable_def (z : M ⊗[R] N) : IsDecomposable R z = ∃ m n, m ⊗ₜ[R] n = z := by rfl

variable {R}

/-- `TensorProduct.IsDecomposable R z` holds iff `m ⊗ₜ[R] n = z` for some `m` and `n`. -/
@[simp, grind =]
theorem isDecomposable_iff {z : M ⊗[R] N} : IsDecomposable R z ↔ ∃ m n, m ⊗ₜ[R] n = z := Iff.rfl

/-- The zero binary tensor `0 : M ⊗[R] N` is decomposable. -/
theorem IsDecomposable.zero : IsDecomposable R (0 : M ⊗[R] N) := ⟨0, 0, by simp⟩

/-- Every pure tensor `m ⊗ₜ[R] n` is decomposable. -/
theorem IsDecomposable.tmul (m : M) (n : N) : IsDecomposable R (m ⊗ₜ[R] n) := ⟨m, n, rfl⟩

/-- Scalar multiples of decomposable binary tensors are decomposable. -/
theorem IsDecomposable.smul (c : R) {z : M ⊗[R] N} (hz : IsDecomposable R z) :
    IsDecomposable R (c • z) := by
  rcases hz with ⟨m, n, rfl⟩; exact ⟨c • m, n, smul_tmul' c m n⟩

/-- `TensorProduct.map f g` preserves decomposability of binary tensors. -/
theorem IsDecomposable.map (f : M →ₗ[R] M') (g : N →ₗ[R] N') {z : M ⊗[R] N}
    (hz : IsDecomposable R z) : IsDecomposable R (TensorProduct.map f g z) := by
  rcases hz with ⟨m, n, rfl⟩; exact ⟨f m, g n, (map_tmul f g m n).symm⟩

/-- `TensorProduct.congr` preserves and reflects `TensorProduct.IsDecomposable`. -/
@[grind =]
theorem isDecomposable_congr_iff (f : M ≃ₗ[R] M') (g : N ≃ₗ[R] N') (z : M ⊗[R] N) :
    IsDecomposable R (TensorProduct.congr f g z) ↔ IsDecomposable R z :=
  ⟨fun ⟨m', n', hm'⟩ ↦
    ⟨f.symm m', g.symm n', (TensorProduct.congr f g).injective (by simpa using hm')⟩,
   fun h ↦ h.map f.toLinearMap g.toLinearMap⟩

/-- `TensorProduct.comm` preserves and reflects `TensorProduct.IsDecomposable`. -/
@[grind =]
theorem isDecomposable_comm_iff (z : M ⊗[R] N) :
    IsDecomposable R (TensorProduct.comm R M N z) ↔ IsDecomposable R z :=
  ⟨fun ⟨n, m, h⟩ ↦ ⟨m, n, (TensorProduct.comm R M N).injective (by simpa using h)⟩,
   fun ⟨m, n, h⟩ ↦ ⟨n, m, by rw [← h, comm_tmul]⟩⟩

private theorem tmul_add_tmul_dualBasis (b₀ : Module.Basis (Fin 2) R M) (χ : M ⊗[R] N) :
    b₀ 0 ⊗ₜ[R] LinearMap.tensorComponent (b₀.dualBasis 0) (TensorProduct.comm R M N χ) +
      b₀ 1 ⊗ₜ[R] LinearMap.tensorComponent (b₀.dualBasis 1) (TensorProduct.comm R M N χ) = χ := by
  have h := LinearMap.sum_tensorComponent_tmul b₀ b₀.coord (fun x ↦ b₀.sum_repr x)
    (TensorProduct.comm R M N χ)
  simpa [Fin.sum_univ_two, b₀.coe_dualBasis, map_sum, comm_tmul, comm_comm] using
    congrArg (TensorProduct.comm R N M) h

private lemma coord_fin_two (b : Module.Basis (Fin 2) R M) :
    b.coord 0 (b 0) = 1 ∧ b.coord 0 (b 1) = 0 ∧ b.coord 1 (b 0) = 0 ∧ b.coord 1 (b 1) = 1 :=
  ⟨by simp, by simp, by simp, by simp⟩

/-- Over any nontrivial commutative semiring `R`, for `Fin 2`-bases `b₀` of `M` and `b₁` of `N`, the
rank-two diagonal sum `b₀ 0 ⊗ₜ b₁ 0 + b₀ 1 ⊗ₜ b₁ 1` is not decomposable. -/
theorem not_isDecomposable_tmul_add_tmul [Nontrivial R]
    (b₀ : Module.Basis (Fin 2) R M) (b₁ : Module.Basis (Fin 2) R N) :
    ¬ IsDecomposable R (b₀ 0 ⊗ₜ[R] b₁ 0 + b₀ 1 ⊗ₜ[R] b₁ 1) := by
  rintro ⟨v₀, v₁, h⟩
  obtain ⟨hb00, hb01, hb10, hb11⟩ := coord_fin_two b₀
  obtain ⟨_, _, hc10, hc11⟩ := coord_fin_two b₁
  have h0 := congrArg
    (fun t ↦ LinearMap.tensorComponent (b₀.coord 0) (TensorProduct.comm R M N t)) h
  have h1 := congrArg
    (fun t ↦ LinearMap.tensorComponent (b₀.coord 1) (TensorProduct.comm R M N t)) h
  simp only [map_add, comm_tmul, LinearMap.tensorComponent_tmul, hb00, hb01, hb10, hb11,
    one_smul, zero_smul, add_zero, zero_add] at h0 h1
  have hrel : b₀.coord 1 v₀ • b₁ 0 = b₀.coord 0 v₀ • b₁ 1 := by
    rw [← h0, ← h1, smul_smul, smul_smul, mul_comm]
  have heval := congrArg (b₁.coord 1) hrel
  rw [map_smul, map_smul, hc10, hc11, smul_eq_mul, smul_eq_mul, mul_zero, mul_one] at heval
  rw [← heval, zero_smul] at h0
  exact b₁.ne_zero 0 h0.symm

end DecomposableSemiring

section TwoDimRankDichotomy

variable {K V₀ V₁ : Type*} [Field K] [AddCommGroup V₀] [AddCommGroup V₁]
  [Module K V₀] [Module K V₁]

/-- Two-dimensional rank dichotomy over a field `K`: when `finrank K V₀ = 2` and `χ ≠ 0`, `χ` is
indecomposable if and only if `LinearMap.tensorComponent.flip (TensorProduct.comm K V₀ V₁ χ)` is
injective. -/
theorem not_isDecomposable_iff_injective_tensorComponent_comm
    (hV₀ : Module.finrank K V₀ = 2) {χ : V₀ ⊗[K] V₁} (hχ : χ ≠ 0) :
    ¬ IsDecomposable K χ ↔
      Function.Injective
        ((LinearMap.tensorComponent (R := K) (M := V₁) (N := V₀)).flip
          (TensorProduct.comm K V₀ V₁ χ)) := by
  have : FiniteDimensional K V₀ := FiniteDimensional.of_finrank_pos (by omega)
  constructor
  · intro hndecomp
    rw [injective_iff_map_eq_zero]
    intro α₀ hα₀
    by_contra hα₀_ne
    obtain ⟨v, hv⟩ : ∃ v : V₀, α₀ v ≠ 0 := by by_contra! hall; exact hα₀_ne (LinearMap.ext hall)
    have hker : Module.finrank K (LinearMap.ker α₀) = 1 := by
      have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero hα₀_ne; omega
    obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun hbot : LinearMap.ker α₀ = ⊥ ↦ by rw [hbot, finrank_bot] at hker; omega)
    have hα₀_u₀ : α₀ u₀ = 0 := LinearMap.mem_ker.mp hu₀_mem
    let u₁ : V₀ := (α₀ v)⁻¹ • v
    have hα₀_u₁ : α₀ u₁ = 1 := by simp [u₁, inv_mul_cancel₀ hv]
    have hli : LinearIndependent K ![u₀, u₁] := by
      rw [LinearIndependent.pair_iff]; intro c₀ c₁ hc
      have happly := congrArg α₀ hc
      simp only [map_add, map_smul, hα₀_u₀, hα₀_u₁, smul_eq_mul, mul_zero, mul_one, zero_add,
        map_zero] at happly
      subst happly; simp only [zero_smul, add_zero, smul_eq_zero] at hc
      exact ⟨hc.resolve_right hu₀_ne, rfl⟩
    let b₀ : Module.Basis (Fin 2) K V₀ :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp [hV₀])
    have hb₀_zero : b₀ 0 = u₀ := by simp [b₀]
    have hb₀_one : b₀ 1 = u₁ := by simp [b₀]
    have hdual_one : b₀.dualBasis 1 = α₀ := b₀.ext fun
      | 0 => by rw [b₀.dualBasis_apply_self, hb₀_zero, hα₀_u₀]; simp
      | 1 => by rw [b₀.dualBasis_apply_self, hb₀_one, hα₀_u₁]; simp
    apply hndecomp
      ⟨b₀ 0, LinearMap.tensorComponent (b₀.dualBasis 0) (TensorProduct.comm K V₀ V₁ χ), ?_⟩
    have hexp := tmul_add_tmul_dualBasis b₀ χ
    have hα₀' : LinearMap.tensorComponent α₀ (TensorProduct.comm K V₀ V₁ χ) = 0 := hα₀
    rwa [hdual_one, hα₀', tmul_zero, add_zero] at hexp
  · rintro hinj ⟨v₀, v₁, rfl⟩
    have hv₀ : v₀ ≠ 0 := by rintro rfl; simp at hχ
    have hev_ne : Module.Dual.eval K V₀ v₀ ≠ 0 := by
      obtain ⟨α, hα⟩ := Module.Projective.exists_dual_eq_one K hv₀
      intro h0; have := DFunLike.congr_fun h0 α; simp [hα] at this
    have hker : Module.finrank K (LinearMap.ker (Module.Dual.eval K V₀ v₀)) = 1 := by
      have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero hev_ne
      rw [Subspace.dual_finrank_eq, hV₀] at h1; omega
    obtain ⟨α, hα_mem, hα_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun hbot : LinearMap.ker (Module.Dual.eval K V₀ v₀) = ⊥ ↦ by
        rw [hbot, finrank_bot] at hker; omega)
    have hα_zero : α v₀ = 0 := hα_mem
    exact hα_ne (hinj (by simp [hα_zero]))

/-- When `finrank K V₀ = finrank K V₁ = 2` and `χ ≠ 0`,
`LinearMap.tensorComponent.flip (TensorProduct.comm K V₀ V₁ χ)` is bijective if and only if
`¬ IsDecomposable K χ`. -/
theorem bijective_tensorComponent_comm_iff_not_isDecomposable
    (hV₀ : Module.finrank K V₀ = 2) (hV₁ : Module.finrank K V₁ = 2)
    {χ : V₀ ⊗[K] V₁} (hχ : χ ≠ 0) :
    Function.Bijective
        ((LinearMap.tensorComponent (R := K) (M := V₁) (N := V₀)).flip
          (TensorProduct.comm K V₀ V₁ χ)) ↔
      ¬ IsDecomposable K χ := by
  have : FiniteDimensional K V₀ := FiniteDimensional.of_finrank_pos (by omega)
  have : FiniteDimensional K V₁ := FiniteDimensional.of_finrank_pos (by omega)
  have hfin_dual : Module.finrank K (Module.Dual K V₀) = Module.finrank K V₁ := by
    rw [Subspace.dual_finrank_eq, hV₀, hV₁]
  refine ⟨fun h ↦ (not_isDecomposable_iff_injective_tensorComponent_comm hV₀ hχ).mpr h.1,
    fun hndecomp ↦ ?_⟩
  have hinj := (not_isDecomposable_iff_injective_tensorComponent_comm hV₀ hχ).mp hndecomp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_dual).mp hinj⟩

/-- For two-dimensional `V₀` and `V₁` and nonzero indecomposable `χ : V₀ ⊗[K] V₁`,
`TensorProduct.indecomposableEquiv` upgrades `LinearMap.tensorComponent.flip (comm χ)` to
`Dual K V₀ ≃ₗ[K] V₁`. -/
noncomputable def indecomposableEquiv
    (hV₀ : Module.finrank K V₀ = 2) (hV₁ : Module.finrank K V₁ = 2)
    {χ : V₀ ⊗[K] V₁} (hχ : χ ≠ 0) (hndecomp : ¬ IsDecomposable K χ) :
    Module.Dual K V₀ ≃ₗ[K] V₁ :=
  LinearEquiv.ofBijective
    ((LinearMap.tensorComponent (R := K) (M := V₁) (N := V₀)).flip
      (TensorProduct.comm K V₀ V₁ χ))
    ((bijective_tensorComponent_comm_iff_not_isDecomposable hV₀ hV₁ hχ).mpr hndecomp)

/-- Definitional unfolding of `TensorProduct.indecomposableEquiv` via `LinearEquiv.ofBijective`. -/
theorem indecomposableEquiv_def
    (hV₀ : Module.finrank K V₀ = 2) (hV₁ : Module.finrank K V₁ = 2)
    {χ : V₀ ⊗[K] V₁} (hχ : χ ≠ 0) (hndecomp : ¬ IsDecomposable K χ) :
    indecomposableEquiv hV₀ hV₁ hχ hndecomp =
      LinearEquiv.ofBijective
        ((LinearMap.tensorComponent (R := K) (M := V₁) (N := V₀)).flip
          (TensorProduct.comm K V₀ V₁ χ))
        ((bijective_tensorComponent_comm_iff_not_isDecomposable hV₀ hV₁ hχ).mpr hndecomp) := by
  rfl

/-- Evaluating `TensorProduct.indecomposableEquiv` at `α` contracts `comm K V₀ V₁ χ` with `α`. -/
@[simp, grind =]
theorem indecomposableEquiv_apply
    (hV₀ : Module.finrank K V₀ = 2) (hV₁ : Module.finrank K V₁ = 2)
    {χ : V₀ ⊗[K] V₁} (hχ : χ ≠ 0) (hndecomp : ¬ IsDecomposable K χ) (α : Module.Dual K V₀) :
    indecomposableEquiv hV₀ hV₁ hχ hndecomp α =
      LinearMap.tensorComponent α (TensorProduct.comm K V₀ V₁ χ) := by rfl

/-- Underlying `K`-linear map of `TensorProduct.indecomposableEquiv`. -/
@[simp, grind =]
theorem toLinearMap_indecomposableEquiv
    (hV₀ : Module.finrank K V₀ = 2) (hV₁ : Module.finrank K V₁ = 2)
    {χ : V₀ ⊗[K] V₁} (hχ : χ ≠ 0) (hndecomp : ¬ IsDecomposable K χ) :
    (indecomposableEquiv hV₀ hV₁ hχ hndecomp).toLinearMap =
      (LinearMap.tensorComponent (R := K) (M := V₁) (N := V₀)).flip
        (TensorProduct.comm K V₀ V₁ χ) := by rfl

end TwoDimRankDichotomy

end TensorProduct

namespace Module.Basis

variable {R V₀ : Type*} [CommRing R] [AddCommGroup V₀] [Module R V₀]

/-- Standard symplectic `R`-linear equivalence `V₀ ≃ₗ[R] Dual R V₀` associated to a `Fin 2`-basis
`b₀` of `V₀`, sending `b₀ 0 ↦ b₀.dualBasis 1` and `b₀ 1 ↦ -b₀.dualBasis 0`. -/
noncomputable def symplecticDualEquiv (b₀ : Module.Basis (Fin 2) R V₀) :
    V₀ ≃ₗ[R] Module.Dual R V₀ :=
  LinearEquiv.ofLinearMap
    (b₀.constr R ![b₀.dualBasis 1, -b₀.dualBasis 0])
    (b₀.dualBasis.constr R ![-b₀ 1, b₀ 0])
    (b₀.dualBasis.ext fun i ↦ by match i with | 0 | 1 => simp)
    (b₀.ext fun i ↦ by match i with | 0 | 1 => simp)

/-- Underlying `R`-linear map of `Module.Basis.symplecticDualEquiv` via `Basis.constr`. -/
theorem symplecticDualEquiv_def (b₀ : Module.Basis (Fin 2) R V₀) :
    b₀.symplecticDualEquiv.toLinearMap = b₀.constr R ![b₀.dualBasis 1, -b₀.dualBasis 0] := by rfl

/-- `Module.Basis.symplecticDualEquiv` maps `b₀ 0` to `b₀.dualBasis 1`. -/
@[simp, grind =]
theorem symplecticDualEquiv_apply_zero (b₀ : Module.Basis (Fin 2) R V₀) :
    b₀.symplecticDualEquiv (b₀ 0) = b₀.dualBasis 1 := by simp [symplecticDualEquiv]

/-- `Module.Basis.symplecticDualEquiv` maps `b₀ 1` to `-b₀.dualBasis 0`. -/
@[simp, grind =]
theorem symplecticDualEquiv_apply_one (b₀ : Module.Basis (Fin 2) R V₀) :
    b₀.symplecticDualEquiv (b₀ 1) = -b₀.dualBasis 0 := by simp [symplecticDualEquiv]

/-- Inverse of `Module.Basis.symplecticDualEquiv` maps `b₀.coord 0` to `-b₀ 1`. -/
@[simp, grind =]
theorem symplecticDualEquiv_symm_apply_coord_zero (b₀ : Module.Basis (Fin 2) R V₀) :
    b₀.symplecticDualEquiv.symm (b₀.coord 0) = -b₀ 1 := by
  rw [← b₀.coe_dualBasis]; simp [symplecticDualEquiv]

/-- Inverse of `Module.Basis.symplecticDualEquiv` maps `b₀.coord 1` to `b₀ 0`. -/
@[simp, grind =]
theorem symplecticDualEquiv_symm_apply_coord_one (b₀ : Module.Basis (Fin 2) R V₀) :
    b₀.symplecticDualEquiv.symm (b₀.coord 1) = b₀ 0 := by
  rw [← b₀.coe_dualBasis]; simp [symplecticDualEquiv]

end Module.Basis

namespace TensorProduct

section AlternatingSubmodule

variable (R W : Type*) [CommRing R] [AddCommGroup W] [Module R W]

/-- Characteristic-free alternating submodule of `W ⊗[R] W`, spanned over `R` by all differences
`x ⊗ₜ[R] y - y ⊗ₜ[R] x` for `x, y : W`. -/
def alternatingSubmodule : Submodule R (W ⊗[R] W) :=
  Submodule.span R {t : W ⊗[R] W | ∃ x y : W, x ⊗ₜ[R] y - y ⊗ₜ[R] x = t}

/-- Definitional unfolding of `TensorProduct.alternatingSubmodule` as an `R`-submodule span. -/
theorem alternatingSubmodule_def :
    alternatingSubmodule R W =
      Submodule.span R {t : W ⊗[R] W | ∃ x y : W, x ⊗ₜ[R] y - y ⊗ₜ[R] x = t} := by rfl

variable {R W}

/-- Every alternating difference `x ⊗ₜ[R] y - y ⊗ₜ[R] x` lies in `alternatingSubmodule R W`. -/
theorem tmul_sub_tmul_mem_alternatingSubmodule (x y : W) :
    x ⊗ₜ[R] y - y ⊗ₜ[R] x ∈ alternatingSubmodule R W :=
  Submodule.subset_span ⟨x, y, rfl⟩

/-- For every `z : W ⊗[R] W`, `z - TensorProduct.comm R W W z` lies in `alternatingSubmodule R W`.
-/
theorem sub_comm_mem_alternatingSubmodule (z : W ⊗[R] W) :
    z - TensorProduct.comm R W W z ∈ alternatingSubmodule R W := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact tmul_sub_tmul_mem_alternatingSubmodule x y
  | add x y hx hy => rw [map_add, add_sub_add_comm]; exact add_mem hx hy

/-- Diagonal tensor product maps `TensorProduct.map f f` preserve `alternatingSubmodule`. -/
theorem map_alternatingSubmodule_le {W₁ W₂ : Type*} [AddCommGroup W₁] [AddCommGroup W₂]
    [Module R W₁] [Module R W₂] (f : W₁ →ₗ[R] W₂) :
    (alternatingSubmodule R W₁).map (TensorProduct.map f f) ≤ alternatingSubmodule R W₂ := by
  rw [alternatingSubmodule_def, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨x, y, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨f x, f y, by simp [map_tmul]⟩

/-- Diagonal tensor product congruences carry `alternatingSubmodule R W₁` onto
`alternatingSubmodule R W₂`. -/
@[grind =]
theorem map_alternatingSubmodule_congr {W₁ W₂ : Type*} [AddCommGroup W₁] [AddCommGroup W₂]
    [Module R W₁] [Module R W₂] (f : W₁ ≃ₗ[R] W₂) :
    (alternatingSubmodule R W₁).map (TensorProduct.congr f f).toLinearMap =
      alternatingSubmodule R W₂ := by
  refine le_antisymm (map_alternatingSubmodule_le f.toLinearMap) ?_
  have hcomp : (TensorProduct.congr f f).toLinearMap ∘ₗ
      TensorProduct.map f.symm.toLinearMap f.symm.toLinearMap = LinearMap.id := by ext x y; simp
  simpa only [← Submodule.map_comp, hcomp, Submodule.map_id] using
    Submodule.map_mono (f := (TensorProduct.congr f f).toLinearMap)
      (map_alternatingSubmodule_le f.symm.toLinearMap)

variable (R W) in
/-- Over any commutative ring `R`, `TensorProduct.alternatingSubmodule R W` is contained in the
`-1`-eigenspace `TauCeti.antisymmetricTensors R W` of the tensor flip. -/
theorem alternatingSubmodule_le_antisymmetricTensors :
    alternatingSubmodule R W ≤ TauCeti.antisymmetricTensors R W := by
  rw [alternatingSubmodule_def, Submodule.span_le]
  rintro _ ⟨x, y, rfl⟩
  exact TauCeti.sub_comm_mem_antisymmetricTensors (x ⊗ₜ[R] y)

variable (R W) in
/-- When `2` is invertible in `R`, the characteristic-free `TensorProduct.alternatingSubmodule R W`
coincides with `TauCeti.antisymmetricTensors R W`. -/
theorem alternatingSubmodule_eq_antisymmetricTensors [Invertible (2 : R)] :
    alternatingSubmodule R W = TauCeti.antisymmetricTensors R W := by
  refine le_antisymm (alternatingSubmodule_le_antisymmetricTensors R W) fun z hz ↦ ?_
  have hcomm : TensorProduct.comm R W W z = -z := TauCeti.mem_antisymmetricTensors.mp hz
  have hz_eq : z = ⅟(2 : R) • (z - TensorProduct.comm R W W z) := by
    rw [hcomm, sub_neg_eq_add, ← two_smul R z, invOf_smul_smul]
  rw [hz_eq]
  exact Submodule.smul_mem _ _ (sub_comm_mem_alternatingSubmodule z)

/-- Determinant-expansion formula for `x ⊗ₜ y - y ⊗ₜ x` in any `Fin 2`-basis `b` of `W`:
`x ⊗ₜ y - y ⊗ₜ x = (b.coord 0 x * b.coord 1 y - b.coord 1 x * b.coord 0 y) •`
`(b 0 ⊗ₜ b 1 - b 1 ⊗ₜ b 0)`. -/
theorem tmul_sub_tmul_eq_smul_basis (b : Module.Basis (Fin 2) R W) (x y : W) :
    x ⊗ₜ[R] y - y ⊗ₜ[R] x =
      (b.coord 0 x * b.coord 1 y - b.coord 1 x * b.coord 0 y) •
        (b 0 ⊗ₜ[R] b 1 - b 1 ⊗ₜ[R] b 0) := by
  have hx : x = b.coord 0 x • b 0 + b.coord 1 x • b 1 := by
    simpa only [Fin.sum_univ_two, Module.Basis.coord_apply] using (b.sum_repr x).symm
  have hy : y = b.coord 0 y • b 0 + b.coord 1 y • b 1 := by
    simpa only [Fin.sum_univ_two, Module.Basis.coord_apply] using (b.sum_repr y).symm
  conv_lhs => rw [hx, hy]
  simp only [add_tmul, tmul_add, smul_tmul, tmul_smul, smul_add, smul_sub, sub_smul, smul_smul,
    mul_comm (b.coord 0 y), mul_comm (b.coord 1 y)]
  abel

/-- For any `Fin 2`-basis `b` of `W`, `alternatingSubmodule R W` is spanned by
`b 0 ⊗ₜ b 1 - b 1 ⊗ₜ b 0`. -/
theorem alternatingSubmodule_eq_span_basis (b : Module.Basis (Fin 2) R W) :
    alternatingSubmodule R W = Submodule.span R {b 0 ⊗ₜ[R] b 1 - b 1 ⊗ₜ[R] b 0} := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (tmul_sub_tmul_mem_alternatingSubmodule (b 0) (b 1)))
  rw [alternatingSubmodule_def, Submodule.span_le]
  rintro t ⟨x, y, rfl⟩
  exact Submodule.mem_span_singleton.mpr
    ⟨b.coord 0 x * b.coord 1 y - b.coord 1 x * b.coord 0 y,
      (tmul_sub_tmul_eq_smul_basis b x y).symm⟩

/-- Over any nontrivial commutative ring `R`, `b 0 ⊗ₜ b 1 - b 1 ⊗ₜ b 0 ≠ 0` for any `Fin 2`-basis.
-/
theorem tmul_sub_tmul_ne_zero [Nontrivial R] (b : Module.Basis (Fin 2) R W) :
    b 0 ⊗ₜ[R] b 1 - b 1 ⊗ₜ[R] b 0 ≠ 0 := by
  intro h
  obtain ⟨hb00, hb01, _, _⟩ := coord_fin_two b
  have h1 : LinearMap.tensorComponent (b.coord 0)
      (TensorProduct.comm R W W (b 0 ⊗ₜ[R] b 1 - b 1 ⊗ₜ[R] b 0)) = 0 := by
    rw [h, map_zero, map_zero]
  simp only [map_sub, comm_tmul, LinearMap.tensorComponent_tmul, hb00, hb01,
    one_smul, zero_smul, sub_zero] at h1
  exact b.ne_zero 1 h1

/-- Over any nontrivial commutative ring `R`, `b 0 ⊗ₜ b 1 - b 1 ⊗ₜ b 0` is not decomposable. -/
theorem not_isDecomposable_tmul_sub_tmul [Nontrivial R] (b : Module.Basis (Fin 2) R W) :
    ¬ IsDecomposable R (b 0 ⊗ₜ[R] b 1 - b 1 ⊗ₜ[R] b 0) := by
  rintro ⟨v₀, v₁, h⟩
  obtain ⟨hb00, hb01, hb10, hb11⟩ := coord_fin_two b
  have h0 := congrArg (fun t ↦ LinearMap.tensorComponent (b.coord 0) (TensorProduct.comm R W W t)) h
  have h1 := congrArg (fun t ↦ LinearMap.tensorComponent (b.coord 1) (TensorProduct.comm R W W t)) h
  simp only [map_sub, comm_tmul, LinearMap.tensorComponent_tmul, hb00, hb01, hb10, hb11,
    one_smul, zero_smul, sub_zero, zero_sub] at h0 h1
  have hrel : b.coord 0 v₀ • (-b 0) = b.coord 1 v₀ • b 1 := by
    rw [← h1, ← h0, smul_smul, smul_smul, mul_comm]
  have heval := congrArg (b.coord 0) hrel
  rw [map_smul, map_neg, map_smul, hb00, hb01, smul_neg, smul_eq_mul, smul_eq_mul,
    mul_one, mul_zero, neg_eq_zero] at heval
  rw [heval, zero_smul] at h0
  exact b.ne_zero 1 h0.symm

end AlternatingSubmodule

section SymplecticAlternatingField

variable {K W V₀ V₁ : Type*} [Field K] [AddCommGroup W] [AddCommGroup V₀] [AddCommGroup V₁]
  [Module K W] [Module K V₀] [Module K V₁]

/-- Over a field `K`, if `finrank K W = 2`, then `finrank K (alternatingSubmodule K W) = 1`. -/
theorem finrank_alternatingSubmodule (hW : Module.finrank K W = 2) :
    Module.finrank K (alternatingSubmodule K W) = 1 := by
  have : FiniteDimensional K W := FiniteDimensional.of_finrank_pos (by omega)
  let b : Module.Basis (Fin 2) K W := (Module.finBasis K W).reindex (finCongr hW)
  rw [alternatingSubmodule_eq_span_basis b, finrank_span_singleton (tmul_sub_tmul_ne_zero b)]

/-- Over a field `K` with `finrank K V₀ = finrank K V₁ = 2`, mapping a nonzero indecomposable `χ` by
`TensorProduct.map b₀.symplecticDualEquiv.toLinearMap (indecomposableEquiv ...).symm.toLinearMap`
yields `-(b₀.dualBasis 0 ⊗ₜ b₀.dualBasis 1 - b₀.dualBasis 1 ⊗ₜ b₀.dualBasis 0)`. -/
theorem map_symplecticDualEquiv_indecomposableEquiv_symm_apply
    (hV₀ : Module.finrank K V₀ = 2) (hV₁ : Module.finrank K V₁ = 2)
    (b₀ : Module.Basis (Fin 2) K V₀) {χ : V₀ ⊗[K] V₁}
    (hχ : χ ≠ 0) (hndecomp : ¬ IsDecomposable K χ) :
    TensorProduct.map b₀.symplecticDualEquiv.toLinearMap
        (indecomposableEquiv hV₀ hV₁ hχ hndecomp).symm.toLinearMap χ =
      -(b₀.dualBasis 0 ⊗ₜ[K] b₀.dualBasis 1 - b₀.dualBasis 1 ⊗ₜ[K] b₀.dualBasis 0) := by
  let eχ := indecomposableEquiv hV₀ hV₁ hχ hndecomp
  let f := TensorProduct.map b₀.symplecticDualEquiv.toLinearMap eχ.symm.toLinearMap
  have hχ_eq : b₀ 0 ⊗ₜ[K] eχ (b₀.dualBasis 0) + b₀ 1 ⊗ₜ[K] eχ (b₀.dualBasis 1) = χ :=
    tmul_add_tmul_dualBasis b₀ χ
  refine (congrArg f hχ_eq.symm).trans ?_
  dsimp only [f]
  rw [map_add, map_tmul, map_tmul, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    Module.Basis.symplecticDualEquiv_apply_zero, Module.Basis.symplecticDualEquiv_apply_one,
    eχ.symm_apply_apply, eχ.symm_apply_apply, neg_tmul]
  abel

/-- Over a field `K` with `finrank K V₀ = finrank K V₁ = 2`, for any `Fin 2`-basis `b₀` of `V₀` and
any nonzero indecomposable tensor `χ : V₀ ⊗[K] V₁`, the map
`TensorProduct.map b₀.symplecticDualEquiv.toLinearMap (indecomposableEquiv ...).symm.toLinearMap`
carries `K ∙ χ` onto `TensorProduct.alternatingSubmodule K (Module.Dual K V₀)`. -/
theorem map_symplecticDualEquiv_indecomposableEquiv_symm_span_eq
    (hV₀ : Module.finrank K V₀ = 2) (hV₁ : Module.finrank K V₁ = 2)
    (b₀ : Module.Basis (Fin 2) K V₀) {χ : V₀ ⊗[K] V₁}
    (hχ : χ ≠ 0) (hndecomp : ¬ IsDecomposable K χ) :
    (Submodule.span K {χ}).map
        (TensorProduct.map b₀.symplecticDualEquiv.toLinearMap
          (indecomposableEquiv hV₀ hV₁ hχ hndecomp).symm.toLinearMap) =
      alternatingSubmodule K (Module.Dual K V₀) := by
  rw [Submodule.map_span, Set.image_singleton,
    map_symplecticDualEquiv_indecomposableEquiv_symm_apply hV₀ hV₁ b₀ hχ hndecomp,
    ← neg_one_smul K (b₀.dualBasis 0 ⊗ₜ[K] b₀.dualBasis 1 - b₀.dualBasis 1 ⊗ₜ[K] b₀.dualBasis 0),
    Submodule.span_singleton_smul_eq isUnit_one.neg,
    alternatingSubmodule_eq_span_basis b₀.dualBasis]

end SymplecticAlternatingField

section Witnesses

variable (R : Type*)

/-- Positive non-vacuity witness on `(R × R) ⊗[R] (R × R)` over any nontrivial commutative semiring
`R`: `(1, 0) ⊗ₜ (1, 0)` is nonzero and decomposable. -/
theorem exists_ne_zero_and_isDecomposable_prod [CommSemiring R] [Nontrivial R] :
    ∃ χ : (R × R) ⊗[R] (R × R), χ ≠ 0 ∧ IsDecomposable R χ := by
  refine ⟨(1, 0) ⊗ₜ[R] (1, 0), ?_, IsDecomposable.tmul (1, 0) (1, 0)⟩
  intro h
  have h1 : LinearMap.tensorComponent ((Module.Basis.finTwoProd R).coord 0)
      (((1 : R), (0 : R)) ⊗ₜ[R] ((1 : R), (0 : R))) = 0 := by rw [h, map_zero]
  simp [Module.Basis.coord_apply] at h1

/-- Negative non-tautology witness on `(R × R) ⊗[R] (R × R)` over any nontrivial commutative
semiring `R`: `(1, 0) ⊗ₜ (1, 0) + (0, 1) ⊗ₜ (0, 1)` is not decomposable. -/
theorem exists_not_isDecomposable_prod [CommSemiring R] [Nontrivial R] :
    ∃ χ : (R × R) ⊗[R] (R × R), ¬ IsDecomposable R χ :=
  ⟨Module.Basis.finTwoProd R 0 ⊗ₜ[R] Module.Basis.finTwoProd R 0 +
      Module.Basis.finTwoProd R 1 ⊗ₜ[R] Module.Basis.finTwoProd R 1,
    not_isDecomposable_tmul_add_tmul (Module.Basis.finTwoProd R) (Module.Basis.finTwoProd R)⟩

/-- Over any nontrivial commutative ring `R`, `(1, 0) ⊗ₜ (0, 1) - (0, 1) ⊗ₜ (1, 0)` lies in
`TensorProduct.alternatingSubmodule R (R × R)`, is nonzero, and is not decomposable. -/
theorem exists_mem_alternatingSubmodule_and_not_isDecomposable_prod [CommRing R] [Nontrivial R] :
    ∃ χ : (R × R) ⊗[R] (R × R),
      χ ≠ 0 ∧ χ ∈ alternatingSubmodule R (R × R) ∧ ¬ IsDecomposable R χ :=
  ⟨Module.Basis.finTwoProd R 0 ⊗ₜ[R] Module.Basis.finTwoProd R 1 -
      Module.Basis.finTwoProd R 1 ⊗ₜ[R] Module.Basis.finTwoProd R 0,
    tmul_sub_tmul_ne_zero (Module.Basis.finTwoProd R),
    tmul_sub_tmul_mem_alternatingSubmodule _ _,
    not_isDecomposable_tmul_sub_tmul (Module.Basis.finTwoProd R)⟩

end Witnesses

end TensorProduct
