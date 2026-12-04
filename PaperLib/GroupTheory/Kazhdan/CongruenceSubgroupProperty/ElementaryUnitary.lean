module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Unitary Diagonalization and Bekka's Elementary Transvection Kernel Bound

For finite-dimensional complex inner product spaces `H`, this file proves that the eigenspaces of
any linear isometric equivalence span `H`, deduces a finite-order operator criterion from uniform
eigenvalue power relations, and establishes Bekka's factorial kernel bound for finite-dimensional
unitary representations of `SL(n, ℤ)` in rank `n ≥ 3`: for `M₀ = (Module.finrank ℂ H)!` and every
pair of distinct indices `i ≠ k` in `Fin n`, `ρ (transvection hik M₀) = 1`.

## Main declarations

* `PaperLib.LinearIsometryEquiv.map_mem_orthogonal_of_invariant`: the orthogonal complement of an
  invariant subspace of a finite-dimensional inner product space is invariant under any linear
  isometric equivalence.
* `PaperLib.LinearIsometryEquiv.iSup_eigenspace_eq_top`: the eigenspaces of a complex linear
  isometric equivalence on a finite-dimensional inner product space span the whole space.
* `PaperLib.LinearIsometryEquiv.pow_eq_one_of_eigenspace`,
  `PaperLib.ContinuousLinearMap.pow_eq_one_of_norm_map_of_hasEigenvalue`,
  `PaperLib.ContRepresentation.IsUnitary.pow_eq_one_of_hasEigenvalue`: if every eigenvalue
  satisfies `μ ^ M = 1`, then the `M`-th power of the unitary operator is the identity.
* `PaperLib.ContRepresentation.eigenvalue_pow_finrank_eigenspace_eq_one_of_commutator`,
  `PaperLib.ContRepresentation.eigenvalue_pow_finrank_factorial_eq_one_of_commutator`,
  `PaperLib.ContRepresentation.IsUnitary.map_pow_eq_one_of_commutator`: Heisenberg commutator
  relation `x * y * x⁻¹ = z * y` (`Commute x z`, `Commute y z`) forces every eigenvalue of `ρ z`
  to be a root of unity of degree dividing `Module.finrank ℂ H` factorial, hence `ρ (z ^ M₀) = 1`
  when `ρ` is unitary.
* `PaperLib.Matrix.SpecialLinearGroup.map_transvection_finrank_factorial_eq_one_of_isUnitary`,
  `PaperLib.Matrix.SpecialLinearGroup.map_transvection_mul_finrank_factorial_eq_one_of_isUnitary`,
  `PaperLib.Matrix.SpecialLinearGroup.map_transvection_of_dvd_of_isUnitary`: Bekka's elementary
  transvection kernel bound for `SL(n, ℤ)` (`3 ≤ n`).
* `PaperLib.Matrix.SpecialLinearGroup.normalClosure_transvection_le_ker_of_isUnitary`,
  `PaperLib.Matrix.SpecialLinearGroup.normalClosure_transvection_le_ker_of_dvd_of_isUnitary`: the
  normal closure of level-`M₀` (or any multiple `M` of `M₀`) elementary transvections lies in
  `ker ρ`.
* Rank-`3` witness and rank-`2` hypothesis-sharpness counterexample:
`PaperLib.Matrix.SpecialLinearGroup.exists_nontrivial_isUnitary_sl3_map_transvection_eq_one`
and
`PaperLib.Matrix.SpecialLinearGroup.exists_isUnitary_sl2_map_transvection_finrank_factorial_ne_one`
(nontrivial `n = 3` witness and `n = 2` sharpness counterexample).
-/

public section

open scoped InnerProductSpace commutatorElement

/-! ### Unitary diagonalization in finite dimensions -/

namespace PaperLib.LinearIsometryEquiv

section Orthogonal

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [FiniteDimensional 𝕜 H]

/-- If a submodule `W` of a finite-dimensional inner product space is invariant under a linear
isometric equivalence `e`, then its orthogonal complement `Wᗮ` is also `e`-invariant. -/
theorem map_mem_orthogonal_of_invariant (e : H ≃ₗᵢ[𝕜] H) {W : Submodule 𝕜 H}
    (hW : ∀ v ∈ W, e v ∈ W) {v : H} (hv : v ∈ Wᗮ) : e v ∈ Wᗮ := by
  have hinj : Function.Injective (e.toLinearMap.restrict hW) := fun x y hxy ↦
    Subtype.ext (e.injective (congrArg Subtype.val hxy))
  have hsurj : Function.Surjective (e.toLinearMap.restrict hW) :=
    LinearMap.surjective_of_injective hinj
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro w hw
  obtain ⟨w₀, hw₀⟩ := hsurj ⟨w, hw⟩
  have hew₀ : e w₀.1 = w := congrArg Subtype.val hw₀
  rw [← hew₀, e.inner_map_map]
  exact hv w₀.1 w₀.2

end Orthogonal

section Complex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma eigenspace_pow_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) {μ : ℂ} {v : V} (hv : v ∈ Module.End.eigenspace T μ) (m : ℕ) :
    (T ^ m) v = μ ^ m • v := by
  rw [Module.End.mem_eigenspace_iff] at hv
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, T.map_smul, hv, smul_smul, pow_succ]

/-- The orthogonal complement of the supremum of all eigenspaces of a linear isometric equivalence
on a finite-dimensional complex inner product space is trivial. -/
theorem orthogonal_iSup_eigenspace_eq_bot (e : H ≃ₗᵢ[ℂ] H) :
    (⨆ μ : ℂ, Module.End.eigenspace e.toLinearMap μ)ᗮ = ⊥ := by
  set W : Submodule ℂ H := ⨆ μ : ℂ, Module.End.eigenspace e.toLinearMap μ
  have hW_inv : ∀ v ∈ W, e v ∈ W := by
    intro v hv
    refine Submodule.iSup_induction (fun μ : ℂ ↦ Module.End.eigenspace e.toLinearMap μ)
      (motive := fun x ↦ e x ∈ W) hv ?_ (by simp [W]) fun x y hx hy ↦ by
        rw [map_add]
        exact W.add_mem hx hy
    intro μ x hx
    refine Submodule.mem_iSup_of_mem μ ?_
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    change e.toLinearMap (e.toLinearMap x) = μ • e.toLinearMap x
    rw [hx, e.toLinearMap.map_smul, hx]
  have hWperp_inv : ∀ v ∈ Wᗮ, e.toLinearMap v ∈ Wᗮ :=
    fun v hv ↦ map_mem_orthogonal_of_invariant e hW_inv hv
  by_contra hne
  have hnt : Nontrivial ↥Wᗮ := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (e.toLinearMap.restrict hWperp_inv)
  obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
  have hv_eig : v.1 ∈ Module.End.eigenspace e.toLinearMap μ := by
    rw [Module.End.mem_eigenspace_iff]
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    exact congrArg Subtype.val hv_mem
  have hvW : v.1 ∈ W := Submodule.mem_iSup_of_mem μ hv_eig
  have hdisj : Disjoint W Wᗮ := (Submodule.isOrtho_orthogonal_right W).disjoint
  have hv0 : v.1 = 0 := Submodule.disjoint_def.mp hdisj v.1 hvW v.2
  exact hv_ne (Subtype.ext hv0)

/-- The eigenspaces of a linear isometric equivalence on a finite-dimensional complex inner product
space span the whole space. -/
@[simp]
theorem iSup_eigenspace_eq_top (e : H ≃ₗᵢ[ℂ] H) :
    (⨆ μ : ℂ, Module.End.eigenspace e.toLinearMap μ) = ⊤ :=
  Submodule.orthogonal_eq_bot_iff.mp (orthogonal_iSup_eigenspace_eq_bot e)

omit [FiniteDimensional ℂ H] in
private lemma toLinearMap_pow (e : H ≃ₗᵢ[ℂ] H) (m : ℕ) :
    (e ^ m).toLinearMap = e.toLinearMap ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext v
    calc
      (e ^ (m + 1)).toLinearMap v = e ((e ^ m) v) := by
        rw [pow_succ']
        rfl
      _ = e.toLinearMap ((e.toLinearMap ^ m) v) :=
        congrArg e.toLinearMap (LinearMap.congr_fun ih v)
      _ = (e.toLinearMap ^ (m + 1)) v := by
        rw [pow_succ', mul_apply_eq_comp]

/-- If every eigenvalue `μ` of a linear isometric equivalence `e` on a finite-dimensional complex
inner product space satisfies `μ ^ M = 1`, then `e ^ M = 1`. -/
theorem pow_eq_one_of_eigenspace (e : H ≃ₗᵢ[ℂ] H) {M : ℕ}
    (hM : ∀ μ : ℂ, Module.End.HasEigenvalue e.toLinearMap μ → μ ^ M = 1) :
    e ^ M = 1 := by
  have hlin : e.toLinearMap ^ M = 1 := by
    have htop : (⨆ μ : ℂ, Module.End.eigenspace e.toLinearMap μ) = ⊤ :=
      iSup_eigenspace_eq_top e
    ext v
    have hv : v ∈ (⨆ μ : ℂ, Module.End.eigenspace e.toLinearMap μ) := by
      rw [htop]
      exact Submodule.mem_top
    refine Submodule.iSup_induction (fun μ : ℂ ↦ Module.End.eigenspace e.toLinearMap μ)
      (motive := fun x ↦ (e.toLinearMap ^ M) x = x) hv ?_ (by simp) ?_
    · intro μ x hx
      rcases eq_or_ne x 0 with rfl | hx0
      · simp
      · have hμ : Module.End.HasEigenvalue e.toLinearMap μ :=
          Module.End.hasEigenvalue_of_hasEigenvector ⟨hx, hx0⟩
        rw [eigenspace_pow_apply e.toLinearMap hx M, hM μ hμ, one_smul]
    · intro x y hx hy
      rw [LinearMap.map_add, hx, hy]
  ext v
  have hv := LinearMap.congr_fun hlin v
  rwa [← toLinearMap_pow e M] at hv

end Complex

end PaperLib.LinearIsometryEquiv

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- If a norm-preserving continuous linear endomorphism `T` on a finite-dimensional complex inner
product space has `μ ^ M = 1` for all its eigenvalues `μ`, then `T ^ M = 1`. -/
theorem pow_eq_one_of_norm_map_of_hasEigenvalue (T : H →L[ℂ] H) (hT : ∀ v, ‖T v‖ = ‖v‖) {M : ℕ}
    (hM : ∀ μ : ℂ, Module.End.HasEigenvalue (T : H →ₗ[ℂ] H) μ → μ ^ M = 1) :
    T ^ M = 1 := by
  let L : H →ₗᵢ[ℂ] H := { toLinearMap := (T : H →ₗ[ℂ] H), norm_map' := hT }
  have hsurj : Function.Surjective L := LinearMap.surjective_of_injective L.injective
  let e : H ≃ₗᵢ[ℂ] H := _root_.LinearIsometryEquiv.ofSurjective L hsurj
  have he_coe : ∀ w : H, e w = T w :=
    fun w ↦ congrFun (_root_.LinearIsometryEquiv.coe_ofSurjective L hsurj) w
  have he_lin : e.toLinearMap = (T : H →ₗ[ℂ] H) := LinearMap.ext he_coe
  have heM : e ^ M = 1 := PaperLib.LinearIsometryEquiv.pow_eq_one_of_eigenspace e (he_lin ▸ hM)
  have hpow : ∀ m : ℕ, ∀ v : H, (T ^ m) v = (e ^ m) v := by
    intro m
    induction m with
    | zero => intro v; rfl
    | succ m ih =>
      intro v
      rw [pow_succ', pow_succ', mul_apply_eq_comp, ih v]
      exact (he_coe ((e ^ m) v)).symm
  ext v
  rw [hpow M v, heM]
  rfl

end PaperLib.ContinuousLinearMap

/-! ### Heisenberg commutator eigenvalue bound and unitary group representations -/

namespace PaperLib.ContRepresentation

open _root_.ContRepresentation

section Commutator

variable {G H : Type*} [Group G] [AddCommGroup H] [TopologicalSpace H]
  [IsTopologicalAddGroup H] [Module ℂ H] [FiniteDimensional ℂ H]

omit [FiniteDimensional ℂ H] in
private lemma mem_eigenspace_map_of_commute (ρ : ContRepresentation ℂ G H) {g z : G}
    (hgz : Commute g z) {μ : ℂ} {v : H}
    (hv : v ∈ Module.End.eigenspace (ρ z : H →ₗ[ℂ] H) μ) :
    ρ g v ∈ Module.End.eigenspace (ρ z : H →ₗ[ℂ] H) μ := by
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  change ρ z (ρ g v) = μ • ρ g v
  change ρ z v = μ • v at hv
  have hmul : ρ z (ρ g v) = ρ g (ρ z v) := by
    rw [← mul_apply_eq_comp, ← map_mul, hgz.symm.eq, map_mul, mul_apply_eq_comp]
  rw [hmul, hv, map_smul]

omit [FiniteDimensional ℂ H] in
/-- In a complex representation `ρ`, if `x` and `y` commute with `z` and satisfy
`x * y * x⁻¹ = z * y`, then every eigenvalue `μ` of `ρ z` satisfies `μ ^ d = 1`, where `d` is the
dimension of the `μ`-eigenspace of `ρ z`. -/
theorem eigenvalue_pow_finrank_eigenspace_eq_one_of_commutator (ρ : ContRepresentation ℂ G H)
    {x y z : G} (hxz : Commute x z) (hyz : Commute y z) (hconj : x * y * x⁻¹ = z * y)
    {μ : ℂ} :
    μ ^ Module.finrank ℂ (Module.End.eigenspace (ρ z : H →ₗ[ℂ] H) μ) = 1 := by
  set E : Submodule ℂ H := Module.End.eigenspace (ρ z : H →ₗ[ℂ] H) μ
  by_cases hE : E = ⊥
  · rw [hE, finrank_bot, pow_zero]
  · let XE : Module.End ℂ E :=
      (ρ x : H →ₗ[ℂ] H).restrict fun v hv ↦ mem_eigenspace_map_of_commute ρ hxz hv
    let XinvE : Module.End ℂ E :=
      (ρ x⁻¹ : H →ₗ[ℂ] H).restrict fun v hv ↦ mem_eigenspace_map_of_commute ρ hxz.inv_left hv
    let YE : Module.End ℂ E :=
      (ρ y : H →ₗ[ℂ] H).restrict fun v hv ↦ mem_eigenspace_map_of_commute ρ hyz hv
    let YinvE : Module.End ℂ E :=
      (ρ y⁻¹ : H →ₗ[ℂ] H).restrict fun v hv ↦ mem_eigenspace_map_of_commute ρ hyz.inv_left hv
    have hXX : XE.comp XinvE = LinearMap.id := by
      ext v
      change ρ x (ρ x⁻¹ v.1) = v.1
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    have hYY : YE.comp YinvE = LinearMap.id := by
      ext v
      change ρ y (ρ y⁻¹ v.1) = v.1
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    have hXYX : (XE.comp YE).comp XinvE = μ • YE := by
      ext v
      change ρ x (ρ y (ρ x⁻¹ v.1)) = μ • (YE v).1
      have hact : ρ x (ρ y (ρ x⁻¹ v.1)) = ρ z (ρ y v.1) := by
        rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
          hconj, map_mul, mul_apply_eq_comp]
      rw [hact]
      exact Module.End.mem_eigenspace_iff.mp (YE v).2
    have hdetX : LinearMap.det XE * LinearMap.det XinvE = 1 := by
      rw [← LinearMap.det_comp, hXX, LinearMap.det_id]
    have hdetY : LinearMap.det YE * LinearMap.det YinvE = 1 := by
      rw [← LinearMap.det_comp, hYY, LinearMap.det_id]
    have hdetY_ne : LinearMap.det YE ≠ 0 := left_ne_zero_of_mul_eq_one hdetY
    have hdet_eq : LinearMap.det ((XE.comp YE).comp XinvE) = LinearMap.det (μ • YE) :=
      congrArg LinearMap.det hXYX
    rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_smul,
      mul_right_comm (LinearMap.det XE) (LinearMap.det YE) (LinearMap.det XinvE),
      hdetX, one_mul] at hdet_eq
    exact mul_right_cancel₀ hdetY_ne (by simpa using hdet_eq.symm)

/-- In a finite-dimensional complex representation `ρ`, if `x` and `y` commute with `z` and satisfy
`x * y * x⁻¹ = z * y`, then every eigenvalue `μ` of `ρ z` satisfies
`μ ^ (Module.finrank ℂ H).factorial = 1`. -/
theorem eigenvalue_pow_finrank_factorial_eq_one_of_commutator (ρ : ContRepresentation ℂ G H)
    {x y z : G} (hxz : Commute x z) (hyz : Commute y z) (hconj : x * y * x⁻¹ = z * y)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (ρ z : H →ₗ[ℂ] H) μ) :
    μ ^ (Module.finrank ℂ H).factorial = 1 := by
  set E : Submodule ℂ H := Module.End.eigenspace (ρ z : H →ₗ[ℂ] H) μ
  have hnt : Nontrivial E :=
    Submodule.nontrivial_iff_ne_bot.mpr (Module.End.hasEigenvalue_iff.mp hμ)
  have hpos : 0 < Module.finrank ℂ E := Module.finrank_pos
  have hle : Module.finrank ℂ E ≤ Module.finrank ℂ H := Submodule.finrank_le E
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hpos hle
  rw [hq, pow_mul, eigenvalue_pow_finrank_eigenspace_eq_one_of_commutator ρ hxz hyz hconj, one_pow]

end Commutator

namespace IsUnitary

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] {ρ : ContRepresentation ℂ G H}

/-- The eigenspaces of any unitary group representation operator on a finite-dimensional complex
inner product space span the whole space. -/
theorem iSup_eigenspace_eq_top (hρ : ρ.IsUnitary) (g : G) :
    (⨆ μ : ℂ, Module.End.eigenspace (ρ g : H →ₗ[ℂ] H) μ) = ⊤ := by
  have heq : (hρ.toLinearIsometryEquiv g).toLinearMap = (ρ g : H →ₗ[ℂ] H) := by
    ext v
    exact congrFun (hρ.coe_toLinearIsometryEquiv g) v
  rw [← heq]
  exact PaperLib.LinearIsometryEquiv.iSup_eigenspace_eq_top (hρ.toLinearIsometryEquiv g)

/-- If every eigenvalue `μ` of a unitary representation operator `ρ g` on a finite-dimensional
complex inner product space satisfies `μ ^ M = 1`, then `ρ g ^ M = 1`. -/
theorem pow_eq_one_of_hasEigenvalue (hρ : ρ.IsUnitary) (g : G) {M : ℕ}
    (hM : ∀ μ : ℂ, Module.End.HasEigenvalue (ρ g : H →ₗ[ℂ] H) μ → μ ^ M = 1) :
    ρ g ^ M = 1 :=
  PaperLib.ContinuousLinearMap.pow_eq_one_of_norm_map_of_hasEigenvalue (ρ g) (hρ.norm_map g) hM

/-- In a finite-dimensional unitary representation `ρ`, if `x` and `y` commute with `z` and satisfy
`x * y * x⁻¹ = z * y`, then `ρ (z ^ (Module.finrank ℂ H).factorial) = 1`. -/
theorem map_pow_eq_one_of_commutator (hρ : ρ.IsUnitary) {x y z : G}
    (hxz : Commute x z) (hyz : Commute y z) (hconj : x * y * x⁻¹ = z * y) :
    ρ (z ^ (Module.finrank ℂ H).factorial) = 1 := by
  rw [map_pow]
  exact pow_eq_one_of_hasEigenvalue hρ z fun μ hμ ↦
    eigenvalue_pow_finrank_factorial_eq_one_of_commutator ρ hxz hyz hconj hμ

end IsUnitary

end PaperLib.ContRepresentation

/-! ### Bekka's elementary transvection kernel bound for `SL(n, ℤ)` (`n ≥ 3`) -/

namespace PaperLib.Matrix.SpecialLinearGroup

open _root_.Matrix (SpecialLinearGroup)
open _root_.Matrix.SpecialLinearGroup

section Bound

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

private lemma exists_ne_and_ne_of_three_le (hn : 3 ≤ n) (i k : Fin n) :
    ∃ j : Fin n, i ≠ j ∧ j ≠ k := by
  by_contra! h
  have key (m : ℕ) (hm : m < n) : i.val = m ∨ k.val = m := by
    by_cases him : i = ⟨m, hm⟩
    · exact Or.inl (congrArg Fin.val him)
    · exact Or.inr (congrArg Fin.val (h ⟨m, hm⟩ him).symm)
  have h0 := key 0 (by omega)
  have h1 := key 1 (by omega)
  have h2 := key 2 (by omega)
  omega

/-- **Bekka's elementary transvection kernel bound**: for `n ≥ 3` and any unitary representation `ρ`
of `SL(n, ℤ)` on a finite-dimensional complex inner product space `H`, every elementary transvection
of parameter `(Module.finrank ℂ H)!` lies in the kernel of `ρ`. -/
theorem map_transvection_finrank_factorial_eq_one_of_isUnitary (hn : 3 ≤ n)
    {ρ : ContRepresentation ℂ (SpecialLinearGroup (Fin n) ℤ) H} (hρ : ρ.IsUnitary)
    {i k : Fin n} (hik : i ≠ k) :
    ρ (transvection hik ((Module.finrank ℂ H).factorial : ℤ)) = 1 := by
  obtain ⟨j, hij, hjk⟩ := exists_ne_and_ne_of_three_le hn i k
  set X : SpecialLinearGroup (Fin n) ℤ := transvection hij 1
  set Y : SpecialLinearGroup (Fin n) ℤ := transvection hjk 1
  set Z : SpecialLinearGroup (Fin n) ℤ := transvection hik 1
  have hxz : Commute X Z := commute_transvection hij hik hij.symm hik.symm 1 1
  have hyz : Commute Y Z := commute_transvection hjk hik hik.symm hjk.symm 1 1
  have hconj : X * Y * X⁻¹ = Z * Y := by
    have hcomm : ⁅X, Y⁆ = Z := by
      simpa [X, Y, Z] using commutatorElement_transvection hij hjk hik (1 : ℤ) 1
    calc
      X * Y * X⁻¹ = X * Y * X⁻¹ * Y⁻¹ * Y := by group
      _ = ⁅X, Y⁆ * Y := by rw [commutatorElement_def]
      _ = Z * Y := by rw [hcomm]
  have hpow : Z ^ (Module.finrank ℂ H).factorial =
      transvection hik ((Module.finrank ℂ H).factorial : ℤ) := by
    rw [transvection_pow, nsmul_one]
  rw [← hpow]
  exact PaperLib.ContRepresentation.IsUnitary.map_pow_eq_one_of_commutator hρ hxz hyz hconj

/-- For `n ≥ 3` and any finite-dimensional unitary representation `ρ` of `SL(n, ℤ)` on `H`, every
elementary transvection whose parameter is a `ℤ`-multiple of `(Module.finrank ℂ H)!` maps to `1`. -/
theorem map_transvection_mul_finrank_factorial_eq_one_of_isUnitary (hn : 3 ≤ n)
    {ρ : ContRepresentation ℂ (SpecialLinearGroup (Fin n) ℤ) H} (hρ : ρ.IsUnitary)
    {i k : Fin n} (hik : i ≠ k) (t : ℤ) :
    ρ (transvection hik (((Module.finrank ℂ H).factorial : ℤ) * t)) = 1 := by
  have heq : (((Module.finrank ℂ H).factorial : ℤ) * t) =
      t • ((Module.finrank ℂ H).factorial : ℤ) := by
    simp [mul_comm]
  rw [heq, ← transvection_zpow]
  have hmem : transvection hik ((Module.finrank ℂ H).factorial : ℤ) ∈ ρ.toMonoidHom.ker :=
    MonoidHom.mem_ker.mpr (map_transvection_finrank_factorial_eq_one_of_isUnitary hn hρ hik)
  exact MonoidHom.mem_ker.mp (Subgroup.zpow_mem _ hmem t)

/-- For `n ≥ 3` and any finite-dimensional unitary representation `ρ` of `SL(n, ℤ)` on `H`, every
elementary transvection whose integer parameter is divisible by `(Module.finrank ℂ H)!` maps to
`1`. -/
theorem map_transvection_of_dvd_of_isUnitary (hn : 3 ≤ n)
    {ρ : ContRepresentation ℂ (SpecialLinearGroup (Fin n) ℤ) H} (hρ : ρ.IsUnitary)
    {i k : Fin n} (hik : i ≠ k) {c : ℤ}
    (hc : ((Module.finrank ℂ H).factorial : ℤ) ∣ c) :
    ρ (transvection hik c) = 1 := by
  obtain ⟨t, rfl⟩ := hc
  exact map_transvection_mul_finrank_factorial_eq_one_of_isUnitary hn hρ hik t

/-- For `n ≥ 3` and any finite-dimensional unitary representation `ρ` of `SL(n, ℤ)` on `H`, the
normal closure of the elementary transvections of level `(Module.finrank ℂ H)!` lies in the kernel
of `ρ`. -/
theorem normalClosure_transvection_le_ker_of_isUnitary (hn : 3 ≤ n)
    {ρ : ContRepresentation ℂ (SpecialLinearGroup (Fin n) ℤ) H} (hρ : ρ.IsUnitary) :
    Subgroup.normalClosure
      {g | ∃ (i j : Fin n) (hij : i ≠ j),
        g = transvection hij ((Module.finrank ℂ H).factorial : ℤ)} ≤
      ρ.toMonoidHom.ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro g ⟨i, j, hij, rfl⟩
  exact MonoidHom.mem_ker.mpr (map_transvection_finrank_factorial_eq_one_of_isUnitary hn hρ hij)

/-- For `n ≥ 3`, any finite-dimensional unitary representation `ρ` of `SL(n, ℤ)` on `H`, and any
natural multiple `M` of `(Module.finrank ℂ H)!`, the normal closure of the level-`M` elementary
transvections lies in the kernel of `ρ`. -/
theorem normalClosure_transvection_le_ker_of_dvd_of_isUnitary (hn : 3 ≤ n)
    {ρ : ContRepresentation ℂ (SpecialLinearGroup (Fin n) ℤ) H} (hρ : ρ.IsUnitary)
    {M : ℕ} (hM : (Module.finrank ℂ H).factorial ∣ M) :
    Subgroup.normalClosure
      {g | ∃ (i j : Fin n) (hij : i ≠ j), g = transvection hij (M : ℤ)} ≤
      ρ.toMonoidHom.ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro g ⟨i, j, hij, rfl⟩
  exact MonoidHom.mem_ker.mpr
    (map_transvection_of_dvd_of_isUnitary hn hρ hij (Int.ofNat_dvd.mpr hM))

end Bound

/-! ### Non-vacuity and rank-`2` sharpness witnesses -/

section Witnesses

private def modTwoPermHom (n : ℕ) :
    SpecialLinearGroup (Fin n) ℤ →* Equiv.Perm (Fin n → ZMod 2) :=
  (MulAction.toPermHom (SpecialLinearGroup (Fin n) (ZMod 2)) (Fin n → ZMod 2)).comp
    (map (Int.castRingHom (ZMod 2)))

private noncomputable def permModTwoRep (n : ℕ) :
    ContRepresentation ℂ (SpecialLinearGroup (Fin n) ℤ)
      (EuclideanSpace ℂ (Fin n → ZMod 2)) :=
  .ofMonoidHom
    { toFun g :=
        let e := _root_.LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (modTwoPermHom n g)
        (e.toContinuousLinearEquiv :
          EuclideanSpace ℂ (Fin n → ZMod 2) →L[ℂ] EuclideanSpace ℂ (Fin n → ZMod 2))
      map_one' := _root_.ContinuousLinearMap.ext fun f ↦ by
        ext v
        simp [_root_.LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.Perm.one_def]
      map_mul' g₁ g₂ := _root_.ContinuousLinearMap.ext fun f ↦ by
        ext v
        simp [_root_.LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.Perm.mul_def] }

private lemma permModTwoRep_ofLp_apply (n : ℕ) (g : SpecialLinearGroup (Fin n) ℤ)
    (f : EuclideanSpace ℂ (Fin n → ZMod 2)) (v : Fin n → ZMod 2) :
    (permModTwoRep n g f).ofLp v = f.ofLp ((modTwoPermHom n g).symm v) := by
  change (_root_.LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (modTwoPermHom n g) f).ofLp v = _
  simp [_root_.LinearIsometryEquiv.piLpCongrLeft_apply]

private lemma isUnitary_permModTwoRep (n : ℕ) : (permModTwoRep n).IsUnitary := by
  rw [_root_.ContRepresentation.isUnitary_iff_norm_map]
  intro g f
  exact (_root_.LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (modTwoPermHom n g)).norm_map f

/-- Nontrivial rank-`3` witness: the `8`-dimensional unitary permutation representation of
`SL(3, ℤ)` on `EuclideanSpace ℂ (Fin 3 → ZMod 2)` is nontrivial (`ρ g ≠ 1` at `e_{0,1}(1)`) and
kills every elementary transvection of parameter `(Module.finrank ℂ H)!`. -/
theorem exists_nontrivial_isUnitary_sl3_map_transvection_eq_one :
    ∃ ρ : ContRepresentation ℂ (SpecialLinearGroup (Fin 3) ℤ)
        (EuclideanSpace ℂ (Fin 3 → ZMod 2)),
      ρ.IsUnitary ∧
      (∃ g, ρ g ≠ 1) ∧
      ∀ (i k : Fin 3) (hik : i ≠ k),
        ρ (transvection hik
          ((Module.finrank ℂ (EuclideanSpace ℂ (Fin 3 → ZMod 2))).factorial : ℤ)) = 1 := by
  refine ⟨permModTwoRep 3, isUnitary_permModTwoRep 3, ?_, fun i k hik ↦
    map_transvection_finrank_factorial_eq_one_of_isUnitary le_rfl (isUnitary_permModTwoRep 3) hik⟩
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  refine ⟨transvection h01 1, ?_⟩
  intro h1
  let v₀ : Fin 3 → ZMod 2 := ![0, 1, 0]
  let f₀ : EuclideanSpace ℂ (Fin 3 → ZMod 2) :=
    WithLp.toLp 2 (fun v : Fin 3 → ZMod 2 ↦ if v = v₀ then (1 : ℂ) else 0)
  have hf₀_eq : permModTwoRep 3 (transvection h01 1) f₀ = f₀ := by
    rw [h1, one_apply_eq_self]
  have happly : (permModTwoRep 3 (transvection h01 1) f₀).ofLp v₀ = f₀.ofLp v₀ :=
    congrFun (congrArg WithLp.ofLp hf₀_eq) v₀
  have hgv₀ : (modTwoPermHom 3 (transvection h01 1)).symm v₀ ≠ v₀ := by
    intro heq
    have hcoord := congrFun heq 0
    have hsymm :
        (modTwoPermHom 3 (transvection h01 1)).symm v₀ =
          transvection h01 (-1 : ZMod 2) • v₀ := by
      have hinv : (transvection h01 (1 : ℤ))⁻¹ = transvection h01 (-1) :=
        inv_eq_of_mul_eq_one_right
          (by rw [← transvection_add, add_neg_cancel, transvection_coeff_zero])
      change (modTwoPermHom 3 (transvection h01 1))⁻¹ v₀ = _
      rw [← map_inv, hinv]
      simp [modTwoPermHom]
    rw [hsymm, transvection_smul_apply_self] at hcoord
    simp [v₀] at hcoord
  rw [permModTwoRep_ofLp_apply] at happly
  have hlhs : f₀.ofLp ((modTwoPermHom 3 (transvection h01 1)).symm v₀) = 0 := by
    simp [f₀, hgv₀]
  have hrhs : f₀.ofLp v₀ = 1 := by
    simp [f₀]
  rw [hlhs, hrhs] at happly
  exact zero_ne_one happly

private def sl2ModTwoSignHom : SpecialLinearGroup (Fin 2) ℤ →* ℤˣ :=
  Equiv.Perm.sign.comp (modTwoPermHom 2)

private noncomputable def sl2SignRep : ContRepresentation ℂ (SpecialLinearGroup (Fin 2) ℤ) ℂ :=
  .ofMonoidHom
    { toFun g := ((sl2ModTwoSignHom g : ℤ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)
      map_one' := by simp
      map_mul' g₁ g₂ := _root_.ContinuousLinearMap.ext fun z ↦ by
        rw [map_mul]
        simp only [Units.val_mul, Int.cast_mul, _root_.ContinuousLinearMap.mul_def,
          _root_.ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, smul_eq_mul]
        ring }

private lemma sl2SignRep_apply (g : SpecialLinearGroup (Fin 2) ℤ) (z : ℂ) :
    sl2SignRep g z = ((sl2ModTwoSignHom g : ℤ) : ℂ) * z := by
  rfl

private lemma zmod_two_eq_zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by
  decide

/-- Hypothesis-sharpness counterexample at `n = 2`: there exists a `1`-dimensional unitary
representation `ρ` of `SL(2, ℤ)` on `ℂ` such that `ρ (transvection (0 ≠ 1) ((finrank ℂ ℂ)!)) ≠ 1`,
showing that the rank assumption `3 ≤ n` in
`map_transvection_finrank_factorial_eq_one_of_isUnitary` cannot be dropped. -/
theorem exists_isUnitary_sl2_map_transvection_finrank_factorial_ne_one :
    ∃ ρ : ContRepresentation ℂ (SpecialLinearGroup (Fin 2) ℤ) ℂ,
      ρ.IsUnitary ∧
      ρ (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) ((Module.finrank ℂ ℂ).factorial : ℤ)) ≠
        1 := by
  refine ⟨sl2SignRep, ?_, ?_⟩
  · rw [_root_.ContRepresentation.isUnitary_iff_norm_map]
    intro g z
    rw [sl2SignRep_apply]
    rcases Int.units_eq_one_or (sl2ModTwoSignHom g) with h | h <;> simp [h]
  · rw [Module.finrank_self, Nat.factorial_one, Nat.cast_one]
    intro h1
    have happly := congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) h1
    let u : Fin 2 → ZMod 2 := ![0, 1]
    let w : Fin 2 → ZMod 2 := ![1, 1]
    have huw : u ≠ w := by
      intro heq
      have h0 := congrFun heq 0
      simp [u, w] at h0
    have hperm :
        MulAction.toPermHom (SpecialLinearGroup (Fin 2) (ZMod 2)) (Fin 2 → ZMod 2)
          (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : ZMod 2)) =
        Equiv.swap u w := by
      ext v i
      change (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : ZMod 2) • v) i =
        (Equiv.swap u w v) i
      have hv : v = ![v 0, v 1] := by ext j; fin_cases j <;> rfl
      rw [hv]
      rcases zmod_two_eq_zero_or_one (v 0) with h0 | h0 <;>
        rcases zmod_two_eq_zero_or_one (v 1) with h1' | h1' <;>
        rw [h0, h1']
      all_goals
        rcases eq_or_ne i 0 with rfl | hi
        · rw [transvection_smul_apply_self]
          simp only [u, w, Equiv.swap_apply_def]
          decide
        · have hi1 : i = 1 := Fin.ext (by omega)
          subst hi1
          rw [transvection_smul_apply_of_ne _ _ _ (Ne.symm zero_ne_one)]
          simp only [u, w, Equiv.swap_apply_def]
          decide
    have hsign : sl2ModTwoSignHom (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) 1) = -1 := by
      simp [sl2ModTwoSignHom, modTwoPermHom, hperm, Equiv.Perm.sign_swap huw]
    rw [sl2SignRep_apply, hsign] at happly
    norm_num at happly

end Witnesses

end PaperLib.Matrix.SpecialLinearGroup
