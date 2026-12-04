module

public import PaperLib.NumberTheory.ModularityLifting.FilteredPhiModule.WeakAdmissibility
public import PaperLib.NumberTheory.PerrinRiouSyntomicRegulator.AmiceIwasawaAlgebra
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tate Twists, Cartier Duality, and Cyclotomic Frobenius Inversion for Filtered $\varphi$-Modules

Under standard Lean axioms, this module develops Tate twists, Cartier-Tate duality, canonical
crystalline filtered $\varphi$-modules, cyclotomic power-series extensions
$D \otimes_K K\llbracket X \rrbracket$, Perrin-Riou Euler factors, and formal inversion of
$1 - \Phi$:

* **Tate twists and Cartier duality**: `tateTwist` ($M(k)$), exact Newton and Hodge endpoint
  shifts, weak admissibility invariance (`tateTwist_isWeaklyAdmissible_iff`), and
  `tateDualPhiModule` ($D^*(1)$) on `Module.Dual K D` preserving crystallinity and obeying the
  exact Frobenius pairing law.
* **Canonical explicit crystalline modules**: the rank-one Tate module `tatePhiModule`
  ($\mathbb{Q}_p(k)$) and the rank-two unramified crystalline module `rankTwoUnramifiedPhiModule`
  with non-split Hodge filtration, stable-line classification, and weak admissibility criterion.
* **Cyclotomic analytic modules and differential twists**: `cyclotomicFrob`, `cyclotomicGammaAct`,
  `cyclotomicPartial`, `cyclotomicNabla`, `cyclotomicDelta`, `cyclotomicExpCoord`,
  `cyclotomicEvalZero`, `cyclotomicLogCoeff`, and bounded operators `cyclotomicFrobBounded`,
  `cyclotomicPsiBounded`, `cyclotomicMellinProjBounded`, proving $\Psi \circ \Phi = \mathrm{id}$,
  $\partial^k \circ \Phi_{M(k)} = \Phi_M \circ \partial^k$, and Taylor extraction.
* **Euler factors and formal $(1 - \Phi)^{-1}$**: `eulerFactorPos`, `eulerFactorDual`,
  `perrinRiouEulerOp` with eigenvector evaluation and exact adjoint-inverse duality
  (`tateDualPhiModule_eulerOp_adjoint`), plus `oneSubFrobInv` with existence, uniqueness,
  $\Gamma$-equivariance, and $\nabla - h$ compatibility on $\Delta_h$.

## References

* J.-M. Fontaine (1994), *Représentations $p$-adiques semi-stables*, Astérisque 223, 113–184.
* B. Perrin-Riou (1994), *Théorie d'Iwasawa des représentations $p$-adiques sur un corps local*,
  Invent. Math. 115, 81–161.
* L. Berger (2003), *Bloch and Kato's exponential map: three explicit formulas*,
  Doc. Math. Extra Vol. Kazuya Kato, 99–129.
-/

public section

noncomputable section

open scoped TensorProduct PowerSeries

namespace SyntomicRegulator

/-! ### 1. Tate twists and Cartier-Tate duality -/

section TateTwist

variable {p : ℕ} {K D : Type*} [Field K] [AddCommGroup D] [Module K D]

private theorem frobenius_smul (M : FilteredPhiNModule p K (RingEquiv.refl K) K D)
    (c : K) (x : D) : M.frobenius (c • x) = c • M.frobenius x :=
  M.frobenius.map_smulₛₗ c x

private theorem frobenius_symm_smul (M : FilteredPhiNModule p K (RingEquiv.refl K) K D)
    (c : K) (x : D) : M.frobenius.symm (c • x) = c • M.frobenius.symm x :=
  M.frobenius.symm.map_smulₛₗ c x

private def frobLin (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) : D →ₗ[K] D where
  toFun := M.frobenius
  map_add' := M.frobenius.map_add
  map_smul' c x := frobenius_smul M c x

private def frobSymmLin (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) : D →ₗ[K] D where
  toFun := M.frobenius.symm
  map_add' := M.frobenius.symm.map_add
  map_smul' c x := frobenius_symm_smul M c x

/-- The $k$-th **Tate twist** $M(k)$ of a filtered $(\varphi, N)$-module $M$ over
$(p, K, \mathrm{id}_K, K)$, scaling Frobenius by $p^{-k}$ and shifting the Hodge filtration via
$\mathrm{Fil}^i(M(k)) = \mathrm{Fil}^{i + k}(M)$. -/
def tateTwist (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (k : ℤ)
    (hp : (p : K) ≠ 0) : FilteredPhiNModule p K (RingEquiv.refl K) K D where
  frobenius :=
    { toFun := fun x ↦ (p : K) ^ (-k) • M.frobenius x
      invFun := fun y ↦ M.frobenius.symm ((p : K) ^ k • y)
      map_add' := fun x y ↦ by rw [map_add, smul_add]
      map_smul' := fun c x ↦ by
        change (p : K) ^ (-k) • M.frobenius (c • x) = c • ((p : K) ^ (-k) • M.frobenius x)
        rw [frobenius_smul, smul_comm]
      left_inv := fun x ↦ by
        simp only [smul_smul, ← zpow_add₀ hp, add_neg_cancel, zpow_zero, one_smul,
          LinearEquiv.symm_apply_apply]
      right_inv := fun y ↦ by
        simp only [LinearEquiv.apply_symm_apply, smul_smul, ← zpow_add₀ hp, neg_add_cancel,
          zpow_zero, one_smul] }
  monodromy := M.monodromy
  filtration := fun i ↦ M.filtration (i + k)
  monodromy_nilpotent := M.monodromy_nilpotent
  monodromy_frobenius x := by
    change M.monodromy ((p : K) ^ (-k) • M.frobenius x) =
      (p : K) • ((p : K) ^ (-k) • M.frobenius (M.monodromy x))
    rw [map_smul, M.monodromy_frobenius x, smul_comm]
  filtration_exhaustiveSeparatedDecreasing := by
    refine ⟨fun i j hij ↦ M.filtration_exhaustiveSeparatedDecreasing.antitone (by omega), ?_, ?_⟩
    · exact ((Equiv.addRight k).iSup_comp (g := M.filtration)).trans
        M.filtration_exhaustiveSeparatedDecreasing.iSup_eq_top
    · exact ((Equiv.addRight k).iInf_comp (g := M.filtration)).trans
        M.filtration_exhaustiveSeparatedDecreasing.iInf_eq_bot

@[simp]
theorem tateTwist_frobenius_apply (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (k : ℤ)
    (hp : (p : K) ≠ 0) (x : D) :
    (tateTwist M k hp).frobenius x = (p : K) ^ (-k) • M.frobenius x := by rfl

@[simp]
theorem tateTwist_frobenius_symm_apply (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (k : ℤ)
    (hp : (p : K) ≠ 0) (y : D) :
    (tateTwist M k hp).frobenius.symm y = M.frobenius.symm ((p : K) ^ k • y) := by rfl

@[simp]
theorem tateTwist_monodromy (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (k : ℤ)
    (hp : (p : K) ≠ 0) : (tateTwist M k hp).monodromy = M.monodromy := by rfl

@[simp]
theorem tateTwist_filtration_apply (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (k : ℤ)
    (hp : (p : K) ≠ 0) (i : ℤ) : (tateTwist M k hp).filtration i = M.filtration (i + k) := by rfl

/-- Crystallinity is preserved and reflected by every Tate twist. -/
theorem tateTwist_isCrystalline (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (k : ℤ)
    (hp : (p : K) ≠ 0) : (tateTwist M k hp).monodromy = 0 ↔ M.monodromy = 0 := by rfl

/-- The zeroth Tate twist is the identity: $M(0) = M$. -/
@[simp]
theorem tateTwist_zero (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (hp : (p : K) ≠ 0) :
    tateTwist M 0 hp = M := by
  ext x
  · rw [tateTwist_frobenius_apply]; simp
  · rfl
  · rw [tateTwist_filtration_apply]; simp

/-- Additivity of Tate twists: $(M(k_1))(k_2) = M(k_1 + k_2)$. -/
theorem tateTwist_add (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (k₁ k₂ : ℤ)
    (hp : (p : K) ≠ 0) :
    tateTwist (tateTwist M k₁ hp) k₂ hp = tateTwist M (k₁ + k₂) hp := by
  ext x
  · simp only [tateTwist_frobenius_apply, smul_smul, ← zpow_add₀ hp]; congr 2; omega
  · rfl
  · simp only [tateTwist_filtration_apply]; rw [add_assoc, add_comm k₂ k₁]

/-- Stability of a $K$-subspace under $(\varphi, N)$ is invariant under Tate twists. -/
theorem tateTwist_isPhiNStable_iff (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (k : ℤ)
    (hp : (p : K) ≠ 0) (D' : Submodule K D) :
    (tateTwist M k hp).IsPhiNStable D' ↔ M.IsPhiNStable D' := by
  simp only [FilteredPhiNModule.isPhiNStable_iff, tateTwist_frobenius_apply, tateTwist_monodromy]
  refine and_congr_left fun _ ↦ ⟨fun h x hx ↦ ?_, fun h x hx ↦ D'.smul_mem _ (h x hx)⟩
  have h1 := D'.smul_mem ((p : K) ^ k) (h x hx)
  rwa [smul_smul, ← zpow_add₀ hp, add_neg_cancel, zpow_zero, one_smul] at h1

private theorem intVal_zpow_of_ne_zero (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0)
    (k : ℤ) : v.intVal (x ^ k) = k * v.intVal x := by
  cases k with
  | ofNat n => simpa [zpow_natCast] using v.intVal_pow_of_ne_zero hx n
  | negSucc n =>
    rw [zpow_negSucc, v.intVal_inv, v.intVal_pow_of_ne_zero hx (n + 1), Int.negSucc_eq]
    push_cast; ring

/-- Newton endpoint shift under a Tate twist:
$t_{N, v}(M(k)) = t_{N, v}(M) - k \cdot \dim_K D \cdot v_0(p)$. -/
theorem tateTwist_newtonEndpoint [FiniteDimensional K D]
    (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (k : ℤ) (hp : (p : K) ≠ 0)
    (v : AddValuation K (WithTop ℤ)) :
    (tateTwist M k hp).newtonEndpoint v =
      M.newtonEndpoint v - k * (Module.finrank K D : ℤ) * v.intVal (p : K) := by
  let b := Module.finBasis K D
  rw [FilteredPhiNModule.newtonEndpoint_def, FilteredPhiNModule.newtonEndpoint_def,
    LinearEquiv.newtonEndpoint_def, LinearEquiv.newtonEndpoint_def,
    Module.Basis.newtonEndpoint_def, Module.Basis.newtonEndpoint_def]
  have hmat : b.semilinearToMatrix (tateTwist M k hp).frobenius.toLinearMap =
      ((p : K) ^ (-k)) • b.semilinearToMatrix M.frobenius.toLinearMap := by
    ext i j
    simp only [Module.Basis.semilinearToMatrix_apply, LinearEquiv.coe_coe,
      tateTwist_frobenius_apply, map_smul, Matrix.smul_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [hmat, Matrix.det_smul, Fintype.card_fin,
    v.intVal_mul_of_ne_zero (pow_ne_zero _ (zpow_ne_zero (-k) hp))
      (b.det_semilinearToMatrix_ne_zero M.frobenius),
    v.intVal_pow_of_ne_zero (zpow_ne_zero (-k) hp), intVal_zpow_of_ne_zero v hp (-k)]
  ring

/-- Hodge endpoint shift under a Tate twist: $t_H(M(k)) = t_H(M) - k \cdot \dim_K D$. -/
theorem tateTwist_hodgeEndpoint [FiniteDimensional K D]
    (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (k : ℤ) (hp : (p : K) ≠ 0) :
    (tateTwist M k hp).hodgeEndpoint = M.hodgeEndpoint - k * (Module.finrank K D : ℤ) := by
  obtain ⟨b, w, hb⟩ := M.filtration_exhaustiveSeparatedDecreasing.exists_isAdaptedZBasis
  have hb' : Submodule.IsAdaptedZBasis (tateTwist M k hp).filtration b (fun s ↦ w s - k) := by
    intro i; change M.filtration (i + k) = _; rw [hb (i + k)]
    congr 2; ext s; simp only [Set.mem_ofPred_eq]; omega
  rw [FilteredPhiNModule.hodgeEndpoint_def, FilteredPhiNModule.hodgeEndpoint_def,
    hb'.hodgeEndpoint_eq_sum, hb.hodgeEndpoint_eq_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [Module.finrank_baseChange, mul_comm]

private theorem tateTwist_subobject_eq [FiniteDimensional K D]
    (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (k : ℤ) (hp : (p : K) ≠ 0)
    (D' : Submodule K D) (hD' : M.IsPhiNStable D') :
    (tateTwist M k hp).subobject D' ((tateTwist_isPhiNStable_iff M k hp D').mpr hD') =
      tateTwist (M.subobject D' hD') k hp := by
  ext x
  · rw [FilteredPhiNModule.subobject_frobenius, FilteredPhiNModule.coe_restrictFrobenius,
      tateTwist_frobenius_apply, tateTwist_frobenius_apply, Submodule.coe_smul_of_tower,
      FilteredPhiNModule.subobject_frobenius, FilteredPhiNModule.coe_restrictFrobenius]
  · rfl
  · rfl

/-- **Invariance of weak admissibility under Tate twists**: relative to any valuation $v$ with
$v_0(p) = 1$, $M(k)$ is weakly admissible if and only if $M$ is weakly admissible. -/
theorem tateTwist_isWeaklyAdmissible_iff [FiniteDimensional K D]
    (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (k : ℤ) (hp : (p : K) ≠ 0)
    {v : AddValuation K (WithTop ℤ)} (hv : v.intVal (p : K) = 1) :
    (tateTwist M k hp).IsWeaklyAdmissible v ↔ M.IsWeaklyAdmissible v := by
  rw [FilteredPhiNModule.isWeaklyAdmissible_iff, FilteredPhiNModule.isWeaklyAdmissible_iff,
    tateTwist_newtonEndpoint M k hp v, tateTwist_hodgeEndpoint M k hp, hv, mul_one]
  refine and_congr (by omega) ⟨fun h D' hD' ↦ ?_, fun h D' hD' ↦ ?_⟩
  · have hsub := h D' ((tateTwist_isPhiNStable_iff M k hp D').mpr hD')
    rw [tateTwist_subobject_eq M k hp D' hD', tateTwist_hodgeEndpoint,
      tateTwist_newtonEndpoint, hv, mul_one] at hsub
    omega
  · have hD'' := (tateTwist_isPhiNStable_iff M k hp D').mp hD'
    have hsub := h D' hD''
    rw [tateTwist_subobject_eq M k hp D' hD'', tateTwist_hodgeEndpoint,
      tateTwist_newtonEndpoint, hv, mul_one]
    omega

end TateTwist

section TateDual

variable {p : ℕ} {K D : Type*} [Field K] [AddCommGroup D] [Module K D] [FiniteDimensional K D]

omit [FiniteDimensional K D] in
private theorem dualMap_pow_eq (f : D →ₗ[K] D) : ∀ n : ℕ, f.dualMap ^ n = (f ^ n).dualMap
  | 0 => by ext ℓ x; simp
  | n + 1 => by rw [pow_succ', pow_succ, dualMap_pow_eq f n]; ext ℓ x; rfl

omit [FiniteDimensional K D] in
private theorem dualMap_zero : LinearMap.dualMap (0 : D →ₗ[K] D) = 0 := by
  ext ℓ x; simp

omit [FiniteDimensional K D] in
private theorem monodromy_frobenius_symm (M : FilteredPhiNModule p K (RingEquiv.refl K) K D)
    (x : D) : M.frobenius.symm (M.monodromy x) = (p : K) • M.monodromy (M.frobenius.symm x) := by
  have h := M.monodromy_frobenius (M.frobenius.symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  have h' := congrArg M.frobenius.symm h
  rwa [frobenius_symm_smul, LinearEquiv.symm_apply_apply] at h'

/-- The **Cartier-Tate dual** $D^*(1)$ of a finite-dimensional filtered $(\varphi, N)$-module
$M$ on $D$, with Frobenius $\varphi^*(\ell) = p^{-1} (\ell \circ \varphi^{-1})$, monodromy
$N^*(\ell) = -\ell \circ N$, and Hodge filtration $(\mathrm{Fil}^{-i} D)^\perp$. -/
def tateDualPhiModule (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (hp : (p : K) ≠ 0) :
    FilteredPhiNModule p K (RingEquiv.refl K) K (Module.Dual K D) where
  frobenius :=
    { toFun := fun ℓ ↦ (p : K)⁻¹ • (ℓ.comp (frobSymmLin M))
      invFun := fun ℓ ↦ (p : K) • (ℓ.comp (frobLin M))
      map_add' := fun ℓ₁ ℓ₂ ↦ by ext x; simp [mul_add]
      map_smul' := fun c ℓ ↦ by
        ext x
        change (p : K)⁻¹ * (c * ℓ (M.frobenius.symm x)) =
          c * ((p : K)⁻¹ * ℓ (M.frobenius.symm x))
        ring
      left_inv := fun ℓ ↦ by
        ext x
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, frobLin, frobSymmLin,
          LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply, smul_eq_mul,
          ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
      right_inv := fun ℓ ↦ by
        ext x
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, frobLin, frobSymmLin,
          LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, smul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hp, one_mul] }
  monodromy := -M.monodromy.dualMap
  filtration := fun i ↦
    (((M.filtration (-i)).map (TensorProduct.lid K D).toLinearMap).dualAnnihilator).comap
      (TensorProduct.lid K (Module.Dual K D)).toLinearMap
  monodromy_nilpotent := by
    obtain ⟨n, hn⟩ := M.monodromy_nilpotent
    exact ⟨n, by rw [neg_pow, dualMap_pow_eq, hn, dualMap_zero, mul_zero]⟩
  monodromy_frobenius ℓ := by
    ext x
    change -((p : K)⁻¹ * ℓ (M.frobenius.symm (M.monodromy x))) =
      (p : K) * ((p : K)⁻¹ * -(ℓ (M.monodromy (M.frobenius.symm x))))
    rw [monodromy_frobenius_symm M x, map_smul, smul_eq_mul]; field_simp [hp]
  filtration_exhaustiveSeparatedDecreasing := by
    obtain ⟨N, _, htop, hbot⟩ := M.filtration_exhaustiveSeparatedDecreasing.exists_stabilization
    let F : ℤ → Submodule K (K ⊗[K] Module.Dual K D) := fun i ↦
      (((M.filtration (-i)).map (TensorProduct.lid K D).toLinearMap).dualAnnihilator).comap
        (TensorProduct.lid K (Module.Dual K D)).toLinearMap
    refine ⟨fun i j hij ↦ Submodule.comap_mono (Submodule.dualAnnihilator_anti
      (Submodule.map_mono (M.filtration_exhaustiveSeparatedDecreasing.antitone (by omega)))),
      top_unique ?_, bot_unique ?_⟩
    · have hF : F (-(N + 1)) = ⊤ := by
        simp only [F, neg_neg, hbot (N + 1) le_rfl, Submodule.map_bot,
          Submodule.dualAnnihilator_bot, Submodule.comap_top]
      exact hF.symm.trans_le (le_iSup F (-(N + 1)))
    · have hF : F N = ⊥ := by
        simp only [F, htop (-N) le_rfl, Submodule.map_top, LinearEquiv.range,
          Submodule.dualAnnihilator_top, Submodule.comap_bot, LinearEquiv.ker]
      exact (iInf_le F N).trans_eq hF

@[simp]
theorem tateDualPhiModule_frobenius_apply (M : FilteredPhiNModule p K (RingEquiv.refl K) K D)
    (hp : (p : K) ≠ 0) (ℓ : Module.Dual K D) (v : D) :
    (tateDualPhiModule M hp).frobenius ℓ v = (p : K)⁻¹ * ℓ (M.frobenius.symm v) := by rfl

@[simp]
theorem tateDualPhiModule_frobenius_symm_apply (M : FilteredPhiNModule p K (RingEquiv.refl K) K D)
    (hp : (p : K) ≠ 0) (ℓ : Module.Dual K D) (v : D) :
    (tateDualPhiModule M hp).frobenius.symm ℓ v = (p : K) * ℓ (M.frobenius v) := by rfl

/-- Exact Frobenius pairing law on Cartier-Tate duals:
$\langle \varphi_{D^*(1)}(\ell), \varphi_D(v) \rangle = p^{-1} \langle \ell, v \rangle$. -/
theorem tateDualPhiModule_pairing_frobenius (M : FilteredPhiNModule p K (RingEquiv.refl K) K D)
    (hp : (p : K) ≠ 0) (ℓ : Module.Dual K D) (v : D) :
    (tateDualPhiModule M hp).frobenius ℓ (M.frobenius v) = (p : K)⁻¹ * ℓ v := by
  rw [tateDualPhiModule_frobenius_apply, LinearEquiv.symm_apply_apply]

/-- Cartier-Tate duality preserves crystallinity. -/
theorem tateDualPhiModule_isCrystalline (M : FilteredPhiNModule p K (RingEquiv.refl K) K D)
    (hp : (p : K) ≠ 0) (hM : M.monodromy = 0) :
    (tateDualPhiModule M hp).monodromy = 0 := by
  change -M.monodromy.dualMap = 0
  rw [hM, dualMap_zero, neg_zero]

end TateDual

/-! ### 2. Canonical explicit crystalline filtered $\varphi$-modules -/

section ExplicitModules

private def tatePhiFiltration (p : ℕ) [Fact p.Prime] (k : ℤ) :
    ℤ → Submodule ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] ℚ_[p]) :=
  fun i ↦ if i ≤ -k then ⊤ else ⊥

private theorem tatePhiFiltration_isAdapted (p : ℕ) [Fact p.Prime] (k : ℤ) :
    Submodule.IsAdaptedZBasis (tatePhiFiltration p k)
      ((Module.Basis.singleton Unit ℚ_[p]).map (TensorProduct.lid ℚ_[p] ℚ_[p]).symm)
      (fun _ : Unit ↦ -k) := by
  intro i
  dsimp only [tatePhiFiltration]
  split_ifs with h
  · have hs : {s : Unit | i ≤ -k} = Set.univ := Set.eq_univ_iff_forall.mpr fun _ ↦ h
    rw [hs, Set.image_univ, Module.Basis.span_eq]
  · have hs : {s : Unit | i ≤ -k} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ↦ h
    rw [hs, Set.image_empty, Submodule.span_empty]

/-- The canonical rank-one crystalline Tate module $\mathbb{Q}_p(k)$ over $\mathbb{Q}_p$ with
Frobenius $\varphi(x) = p^{-k} x$, monodromy $N = 0$, and Hodge jump $-k$. -/
def tatePhiModule (p : ℕ) [hp : Fact p.Prime] (k : ℤ) :
    FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] ℚ_[p] where
  frobenius :=
    { toFun := fun x ↦ (p : ℚ_[p]) ^ (-k) * x
      invFun := fun x ↦ (p : ℚ_[p]) ^ k * x
      map_add' := fun _ _ ↦ mul_add _ _ _
      map_smul' := fun r x ↦ by simp [mul_left_comm]
      left_inv := fun x ↦ by
        have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        dsimp only; rw [← mul_assoc, ← zpow_add₀ hp0, add_neg_cancel, zpow_zero, one_mul]
      right_inv := fun x ↦ by
        have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        dsimp only; rw [← mul_assoc, ← zpow_add₀ hp0, neg_add_cancel, zpow_zero, one_mul] }
  monodromy := 0
  filtration := tatePhiFiltration p k
  monodromy_nilpotent := IsNilpotent.zero
  monodromy_frobenius _ := by
    change (0 : ℚ_[p]) = p • ((p : ℚ_[p]) ^ (-k) * 0)
    simp
  filtration_exhaustiveSeparatedDecreasing :=
    (tatePhiFiltration_isAdapted p k).isExhaustiveSeparatedDecreasing

theorem tatePhiModule_isCrystalline (p : ℕ) [Fact p.Prime] (k : ℤ) :
    (tatePhiModule p k).monodromy = 0 := by rfl

@[simp]
theorem tatePhiModule_frobenius_apply (p : ℕ) [Fact p.Prime] (k : ℤ) (x : ℚ_[p]) :
    (tatePhiModule p k).frobenius x = (p : ℚ_[p]) ^ (-k) * x := by rfl

private theorem tatePhiModule_hodgeEndpoint (p : ℕ) [Fact p.Prime] (k : ℤ) :
    (tatePhiModule p k).hodgeEndpoint = -k := by
  rw [FilteredPhiNModule.hodgeEndpoint_def]
  change Submodule.hodgeEndpoint (tatePhiFiltration p k) = -k
  simpa using (tatePhiFiltration_isAdapted p k).hodgeEndpoint_eq_sum

private theorem tatePhiModule_newtonEndpoint (p : ℕ) [hp : Fact p.Prime] (k : ℤ) :
    (tatePhiModule p k).newtonEndpoint (Padic.addValuation (p := p)) = -k := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hv : (Padic.addValuation (p := p)).IsSigmaInvariant (RingEquiv.refl ℚ_[p]).toRingHom :=
    fun _ ↦ rfl
  let b := Module.Basis.singleton Unit ℚ_[p]
  rw [FilteredPhiNModule.newtonEndpoint_def, LinearEquiv.newtonEndpoint_eq_basis hv b,
    Module.Basis.newtonEndpoint_def, Matrix.det_unique, Module.Basis.semilinearToMatrix_apply]
  simp only [LinearEquiv.coe_coe, b, Module.Basis.singleton_apply, tatePhiModule_frobenius_apply,
    mul_one, Module.Basis.singleton_repr]
  rw [intVal_zpow_of_ne_zero _ hp0 (-k),
    (AddValuation.isUnramifiedPadicValuation_padic p).intVal_natCast, mul_one]

theorem tatePhiModule_isWeaklyAdmissible (p : ℕ) [hp : Fact p.Prime] (k : ℤ) :
    (tatePhiModule p k).IsWeaklyAdmissible (Padic.addValuation (p := p)) := by
  have hv : (Padic.addValuation (p := p)).IsSigmaInvariant (RingEquiv.refl ℚ_[p]).toRingHom :=
    fun _ ↦ rfl
  rw [FilteredPhiNModule.isWeaklyAdmissible_iff]
  refine ⟨by rw [tatePhiModule_newtonEndpoint, tatePhiModule_hodgeEndpoint], fun D' hD' ↦ ?_⟩
  by_cases hbot : D' = ⊥
  · subst hbot
    have hN : ((tatePhiModule p k).subobject ⊥ hD').newtonEndpoint
        (Padic.addValuation (p := p)) = 0 := by
      rw [FilteredPhiNModule.newtonEndpoint_def, LinearEquiv.newtonEndpoint_eq_basis hv
        (Module.Basis.empty (ι := Empty) (⊥ : Submodule ℚ_[p] ℚ_[p])),
        Module.Basis.newtonEndpoint_def]; simp
    have hH : ((tatePhiModule p k).subobject ⊥ hD').hodgeEndpoint = 0 := by
      rw [FilteredPhiNModule.hodgeEndpoint_def, Submodule.hodgeEndpoint_def]
      refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
      rw [show Submodule.zGradedDim (((tatePhiModule p k).subobject ⊥ hD').filtration) i = 0 from
        Module.finrank_zero_of_subsingleton]; simp
    rw [hH, hN]
  · have htop : D' = ⊤ := by
      have hle : Module.finrank ℚ_[p] D' ≤ 1 := by
        simpa [Module.finrank_self] using Submodule.finrank_le D'
      have hne0 : Module.finrank ℚ_[p] D' ≠ 0 := fun h0 ↦ hbot (Submodule.finrank_eq_zero.mp h0)
      exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_self]; omega)
    subst htop
    let T : Submodule ℚ_[p] ℚ_[p] := ⊤
    let eTop : T ≃ₗ[ℚ_[p]] ℚ_[p] := Submodule.topEquiv
    let bTop := (Module.Basis.singleton Unit ℚ_[p]).map eTop.symm
    have hH : ((tatePhiModule p k).subobject T hD').hodgeEndpoint =
        (tatePhiModule p k).hodgeEndpoint := by
      let eBase := eTop.baseChange ℚ_[p] ℚ_[p] T ℚ_[p]
      have hfil : ((tatePhiModule p k).subobject T hD').filtration =
          Submodule.pullbackZFiltration eBase.toLinearMap (tatePhiModule p k).filtration := rfl
      rw [FilteredPhiNModule.hodgeEndpoint_def, hfil, Submodule.hodgeEndpoint_pullback_linearEquiv]
      rfl
    have hN : ((tatePhiModule p k).subobject T hD').newtonEndpoint
        (Padic.addValuation (p := p)) = -k := by
      have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      rw [FilteredPhiNModule.newtonEndpoint_def, LinearEquiv.newtonEndpoint_eq_basis hv bTop,
        Module.Basis.newtonEndpoint_def, Matrix.det_unique, Module.Basis.semilinearToMatrix_apply]
      simp only [LinearEquiv.coe_coe, bTop, eTop, Module.Basis.map_apply, Module.Basis.map_repr,
        LinearEquiv.trans_apply, LinearEquiv.symm_symm, FilteredPhiNModule.subobject_frobenius,
        Module.Basis.singleton_apply, Module.Basis.singleton_repr]
      rw [Submodule.topEquiv_apply, FilteredPhiNModule.coe_restrictFrobenius]
      change (Padic.addValuation (p := p)).intVal ((tatePhiModule p k).frobenius 1) = -k
      rw [tatePhiModule_frobenius_apply, mul_one, intVal_zpow_of_ne_zero _ hp0 (-k),
        (AddValuation.isUnramifiedPadicValuation_padic p).intVal_natCast, mul_one]
    rw [hH, hN, tatePhiModule_hodgeEndpoint]

private def rankTwoBasis (K : Type*) [Field K] :
    Module.Basis (Fin 2) K (K ⊗[K] (Fin 2 → K)) :=
  Module.Basis.ofEquivFun
    { toFun := fun z ↦ let w := TensorProduct.lid K (Fin 2 → K) z; ![w 0 - w 1, w 1]
      invFun := fun c ↦ (1 : K) ⊗ₜ[K] ![c 0 + c 1, c 1]
      map_add' := fun z₁ z₂ ↦ by
        ext i; fin_cases i
        · simp [map_add]; ring
        · simp [map_add]
      map_smul' := fun r z ↦ by
        ext i; fin_cases i
        · simp [map_smul]; ring
        · simp [map_smul]
      left_inv := fun z ↦ (TensorProduct.lid K (Fin 2 → K)).injective
        (by ext i; fin_cases i <;> simp)
      right_inv := fun c ↦ by ext i; fin_cases i <;> simp }

private theorem rankTwoBasis_one (K : Type*) [Field K] :
    rankTwoBasis K 1 = (1 : K) ⊗ₜ[K] (![1, 1] : Fin 2 → K) := by
  change (1 : K) ⊗ₜ[K] _ = _
  congr 1; ext i; fin_cases i <;> simp

private def rankTwoFiltration (K : Type*) [Field K] : ℤ → Submodule K (K ⊗[K] (Fin 2 → K)) :=
  fun i ↦
    if i ≤ 0 then ⊤
    else if i = 1 then Submodule.span K {(1 : K) ⊗ₜ[K] (![1, 1] : Fin 2 → K)}
    else ⊥

private theorem rankTwoFiltration_isAdapted (K : Type*) [Field K] :
    Submodule.IsAdaptedZBasis (rankTwoFiltration K) (rankTwoBasis K) (![0, 1] : Fin 2 → ℤ) := by
  intro i; dsimp only [rankTwoFiltration]; split_ifs with h0 h1
  · have hs : {s : Fin 2 | i ≤ (![0, 1] : Fin 2 → ℤ) s} = Set.univ := by
      ext s; fin_cases s <;> simp <;> omega
    rw [hs, Set.image_univ, (rankTwoBasis K).span_eq]
  · subst h1
    have hs : {s : Fin 2 | (1 : ℤ) ≤ (![0, 1] : Fin 2 → ℤ) s} = {(1 : Fin 2)} := by
      ext s; fin_cases s <;> simp
    rw [hs, Set.image_singleton, rankTwoBasis_one]
  · have hs : {s : Fin 2 | i ≤ (![0, 1] : Fin 2 → ℤ) s} = ∅ := by
      ext s; fin_cases s <;> simp <;> omega
    rw [hs, Set.image_empty, Submodule.span_empty]

/-- The canonical rank-two unramified crystalline filtered $\varphi$-module on $K^2$ with
diagonal Frobenius $(x_0, x_1) \mapsto (\alpha x_0, \beta x_1)$, $N = 0$, and non-split Hodge
filtration $\mathrm{Fil}^i = \top$ ($i \le 0$), $\mathrm{Fil}^1 = K \cdot (1, 1)$, and
$\mathrm{Fil}^i = \bot$ ($i \ge 2$). -/
def rankTwoUnramifiedPhiModule (p : ℕ) (K : Type*) [Field K] (α β : Kˣ) :
    FilteredPhiNModule p K (RingEquiv.refl K) K (Fin 2 → K) where
  frobenius :=
    { toFun := fun v ↦ ![(α : K) * v 0, (β : K) * v 1]
      invFun := fun v ↦ ![(α⁻¹ : Kˣ) * v 0, (β⁻¹ : Kˣ) * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp [mul_left_comm]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp }
  monodromy := 0
  filtration := rankTwoFiltration K
  monodromy_nilpotent := IsNilpotent.zero
  monodromy_frobenius _ := by
    rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero]
  filtration_exhaustiveSeparatedDecreasing :=
    (rankTwoFiltration_isAdapted K).isExhaustiveSeparatedDecreasing

theorem rankTwoUnramifiedPhiModule_isCrystalline (p : ℕ) (K : Type*) [Field K] (α β : Kˣ) :
    (rankTwoUnramifiedPhiModule p K α β).monodromy = 0 := by rfl

@[simp]
theorem rankTwoUnramifiedPhiModule_frobenius_apply (p : ℕ) (K : Type*) [Field K] (α β : Kˣ)
    (v : Fin 2 → K) :
    (rankTwoUnramifiedPhiModule p K α β).frobenius v = ![(α : K) * v 0, (β : K) * v 1] := by rfl

/-- Hodge endpoint of `rankTwoUnramifiedPhiModule`: $t_H = 1$. -/
theorem rankTwoUnramifiedPhiModule_hodgeEndpoint (p : ℕ) (K : Type*) [Field K] (α β : Kˣ) :
    (rankTwoUnramifiedPhiModule p K α β).hodgeEndpoint = 1 := by
  rw [FilteredPhiNModule.hodgeEndpoint_def]
  change Submodule.hodgeEndpoint (rankTwoFiltration K) = 1
  rw [(rankTwoFiltration_isAdapted K).hodgeEndpoint_eq_sum]; simp [Fin.sum_univ_two]

/-- Newton endpoint of `rankTwoUnramifiedPhiModule`: $t_{N, v} = v_0(\alpha) + v_0(\beta)$. -/
theorem rankTwoUnramifiedPhiModule_newtonEndpoint (p : ℕ) (K : Type*) [Field K] (α β : Kˣ)
    (v : AddValuation K (WithTop ℤ)) :
    (rankTwoUnramifiedPhiModule p K α β).newtonEndpoint v =
      v.intVal (α : K) + v.intVal (β : K) := by
  have hv : v.IsSigmaInvariant (RingEquiv.refl K).toRingHom := fun _ ↦ rfl
  let b := Pi.basisFun K (Fin 2)
  rw [FilteredPhiNModule.newtonEndpoint_def, LinearEquiv.newtonEndpoint_eq_basis hv b,
    Module.Basis.newtonEndpoint_def]
  have hmat : b.semilinearToMatrix (rankTwoUnramifiedPhiModule p K α β).frobenius.toLinearMap =
      Matrix.diagonal ![(α : K), (β : K)] := by
    ext i j
    rw [Module.Basis.semilinearToMatrix_apply, LinearEquiv.coe_coe,
      rankTwoUnramifiedPhiModule_frobenius_apply]
    fin_cases i <;> fin_cases j <;> simp [b]
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_two]
  exact v.intVal_mul_of_ne_zero α.ne_zero β.ne_zero

/-- Classification of proper $(\varphi, N)$-stable subspaces of `rankTwoUnramifiedPhiModule` when
$\alpha \ne \beta$: the only proper nontrivial stable lines are the two coordinate axes. -/
theorem rankTwoUnramifiedPhiModule_proper_stable_lines (p : ℕ) (K : Type*) [Field K] (α β : Kˣ)
    (hαβ : (α : K) ≠ (β : K)) {D' : Submodule K (Fin 2 → K)}
    (hD' : (rankTwoUnramifiedPhiModule p K α β).IsPhiNStable D')
    (hbot : D' ≠ ⊥) (htop : D' ≠ ⊤) :
    D' = Submodule.span K {![(1 : K), 0]} ∨ D' = Submodule.span K {![(0 : K), 1]} := by
  have hdim_le : Module.finrank K D' ≤ 2 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le D'
  have hdim_ne0 : Module.finrank K D' ≠ 0 := fun h0 ↦ hbot (Submodule.finrank_eq_zero.mp h0)
  have hdim_ne2 : Module.finrank K D' ≠ 2 := fun h2 ↦
    htop (Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using h2))
  have hdim1 : Module.finrank K D' = 1 := by omega
  obtain ⟨v, hvD, hv0⟩ : ∃ v ∈ D', v ≠ 0 := by
    by_contra hall; push Not at hall; exact hbot ((Submodule.eq_bot_iff D').mpr hall)
  have hspan : Submodule.span K {v} = D' :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem v D').mpr hvD)
      (by rw [finrank_span_singleton hv0, hdim1])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hD'.1 v hvD)
  rw [rankTwoUnramifiedPhiModule_frobenius_apply] at hc
  have hc0 : c * v 0 = (α : K) * v 0 := by simpa using congrFun hc 0
  have hc1 : c * v 1 = (β : K) * v 1 := by simpa using congrFun hc 1
  by_cases hv00 : v 0 = 0
  · right
    have hv1 : v 1 ≠ 0 := fun h ↦ hv0 (by ext i; fin_cases i <;> assumption)
    have hveq : v = v 1 • ![(0 : K), 1] := by ext i; fin_cases i <;> simp [hv00]
    rw [← hspan, hveq, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hv1)]
  · left
    have hv1 : v 1 = 0 := by
      by_contra h1
      exact hαβ ((mul_right_cancel₀ hv00 hc0).symm.trans (mul_right_cancel₀ h1 hc1))
    have hveq : v = v 0 • ![(1 : K), 0] := by ext i; fin_cases i <;> simp [hv1]
    rw [← hspan, hveq, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hv00)]

private theorem hodgeEndpoint_subobject_coord_line (p : ℕ) (K : Type*) [Field K] (α β : Kˣ)
    (e : Fin 2 → K) (hne : e 0 ≠ e 1)
    (hD' : (rankTwoUnramifiedPhiModule p K α β).IsPhiNStable (Submodule.span K {e})) :
    ((rankTwoUnramifiedPhiModule p K α β).subobject (Submodule.span K {e}) hD').hodgeEndpoint =
      0 := by
  let L := Submodule.span K {e}
  have hfil : ((rankTwoUnramifiedPhiModule p K α β).subobject L hD').filtration =
      Submodule.stepZFiltration K (K ⊗[K] L) 0 := by
    funext i
    change (rankTwoFiltration K i).comap (L.subtype.baseChange K) =
      Submodule.stepZFiltration K (K ⊗[K] L) 0 i
    rw [Submodule.stepZFiltration_apply]; dsimp only [rankTwoFiltration]; split_ifs with h0 h1
    · rw [Submodule.comap_top]
    · subst h1; rw [eq_bot_iff]; intro z hz
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_comap.mp hz)
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (TensorProduct.lid K L z).2
      have hze : z = a ⊗ₜ[K] ⟨e, Submodule.subset_span (Set.mem_singleton e)⟩ :=
        (TensorProduct.lid K L).injective (Subtype.ext (by simpa using ha.symm))
      rw [hze] at hc ⊢
      have hlid := congrArg (TensorProduct.lid K (Fin 2 → K)) hc
      simp only [map_smul, LinearMap.baseChange_tmul, Submodule.coe_subtype, TensorProduct.lid_tmul,
        one_smul] at hlid
      have h0eq : c = a * e 0 := by simpa using congrFun hlid 0
      have h1eq : c = a * e 1 := by simpa using congrFun hlid 1
      have ha0 : a = 0 := by
        by_contra ha; exact hne (mul_left_cancel₀ ha (h0eq.symm.trans h1eq))
      rw [ha0, TensorProduct.zero_tmul, Submodule.mem_bot]
    · rw [Submodule.comap_bot, LinearMap.ker_eq_bot.mpr]
      obtain ⟨r, hr⟩ := L.subtype.exists_leftInverse_of_injective L.ker_subtype
      have hcomp : (r.baseChange K).comp (L.subtype.baseChange K) = LinearMap.id := by
        rw [← LinearMap.baseChange_comp, hr, LinearMap.baseChange_id]
      exact Function.LeftInverse.injective fun z ↦ LinearMap.congr_fun hcomp z
  rw [FilteredPhiNModule.hodgeEndpoint_def, hfil, Submodule.hodgeEndpoint_stepZFiltration, zero_mul]

private theorem newtonEndpoint_subobject_eigenline (p : ℕ) (K : Type*) [Field K] (α β : Kˣ)
    (v : AddValuation K (WithTop ℤ)) (e : Fin 2 → K) (he0 : e ≠ 0) (c : K)
    (hφe : (rankTwoUnramifiedPhiModule p K α β).frobenius e = c • e)
    (hD' : (rankTwoUnramifiedPhiModule p K α β).IsPhiNStable (Submodule.span K {e})) :
    ((rankTwoUnramifiedPhiModule p K α β).subobject (Submodule.span K {e}) hD').newtonEndpoint v =
      v.intVal c := by
  have hv : v.IsSigmaInvariant (RingEquiv.refl K).toRingHom := fun _ ↦ rfl
  let L := Submodule.span K {e}
  let eL : L := ⟨e, Submodule.subset_span (Set.mem_singleton e)⟩
  let b : Module.Basis Unit K L := Module.Basis.mk
    (v := fun _ : Unit ↦ eL)
    (linearIndependent_unique_iff.mpr (fun h ↦ he0 (congrArg Subtype.val h)))
    (fun ⟨_, hx⟩ _ ↦ by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [Set.range_const, Submodule.mem_span_singleton]; exact ⟨a, Subtype.ext rfl⟩)
  rw [FilteredPhiNModule.newtonEndpoint_def, LinearEquiv.newtonEndpoint_eq_basis hv b,
    Module.Basis.newtonEndpoint_def, Matrix.det_unique, Module.Basis.semilinearToMatrix_apply]
  have hact : ((rankTwoUnramifiedPhiModule p K α β).subobject L hD').frobenius.toLinearMap
      (b default) = c • b default := by
    apply Subtype.ext; simp only [b, Module.Basis.mk_apply]; exact hφe
  rw [hact, LinearEquiv.map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

/-- **Weak admissibility of `rankTwoUnramifiedPhiModule`**: whenever $\alpha \ne \beta$ satisfy
$v_0(\alpha) \ge 0$, $v_0(\beta) \ge 0$, and $v_0(\alpha) + v_0(\beta) = 1$, the rank-two
unramified crystalline module is weakly admissible relative to $v$. -/
theorem rankTwoUnramifiedPhiModule_isWeaklyAdmissible (p : ℕ) (K : Type*) [Field K] (α β : Kˣ)
    (v : AddValuation K (WithTop ℤ)) (hαβ : (α : K) ≠ (β : K))
    (hα0 : 0 ≤ v.intVal (α : K)) (hβ0 : 0 ≤ v.intVal (β : K))
    (hsum : v.intVal (α : K) + v.intVal (β : K) = 1) :
    (rankTwoUnramifiedPhiModule p K α β).IsWeaklyAdmissible v := by
  have hv : v.IsSigmaInvariant (RingEquiv.refl K).toRingHom := fun _ ↦ rfl
  rw [FilteredPhiNModule.isWeaklyAdmissible_iff,
    rankTwoUnramifiedPhiModule_newtonEndpoint, rankTwoUnramifiedPhiModule_hodgeEndpoint]
  refine ⟨hsum, fun D' hD' ↦ ?_⟩
  by_cases hbot : D' = ⊥
  · subst hbot
    have hN0 : ((rankTwoUnramifiedPhiModule p K α β).subobject ⊥ hD').newtonEndpoint v = 0 := by
      rw [FilteredPhiNModule.newtonEndpoint_def,
        LinearEquiv.newtonEndpoint_eq_basis hv
          (Module.Basis.empty (ι := Empty) (⊥ : Submodule K (Fin 2 → K))),
        Module.Basis.newtonEndpoint_def]; simp
    have hH0 : ((rankTwoUnramifiedPhiModule p K α β).subobject ⊥ hD').hodgeEndpoint = 0 := by
      rw [FilteredPhiNModule.hodgeEndpoint_def, Submodule.hodgeEndpoint_def]
      refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
      have h0 : Submodule.zGradedDim
          ((rankTwoUnramifiedPhiModule p K α β).subobject ⊥ hD').filtration i = 0 :=
        Module.finrank_zero_of_subsingleton
      rw [h0]; simp
    rw [hN0, hH0]
  · by_cases htop : D' = ⊤
    · subst htop
      let T : Submodule K (Fin 2 → K) := ⊤
      let eTop : T ≃ₗ[K] (Fin 2 → K) := Submodule.topEquiv
      let bTop := (Pi.basisFun K (Fin 2)).map eTop.symm
      have hNT : ((rankTwoUnramifiedPhiModule p K α β).subobject T hD').newtonEndpoint v = 1 := by
        rw [FilteredPhiNModule.newtonEndpoint_def, LinearEquiv.newtonEndpoint_eq_basis hv bTop,
          Module.Basis.newtonEndpoint_def]
        have hmat : bTop.semilinearToMatrix
            ((rankTwoUnramifiedPhiModule p K α β).subobject T hD').frobenius.toLinearMap =
            Matrix.diagonal ![(α : K), (β : K)] := by
          ext i j; rw [Module.Basis.semilinearToMatrix_apply, LinearEquiv.coe_coe]
          simp only [bTop, eTop, Module.Basis.map_apply, Module.Basis.map_repr,
            LinearEquiv.trans_apply, LinearEquiv.symm_symm, FilteredPhiNModule.subobject_frobenius,
            Pi.basisFun_apply, Pi.basisFun_repr]
          rw [Submodule.topEquiv_apply, FilteredPhiNModule.coe_restrictFrobenius]
          change (rankTwoUnramifiedPhiModule p K α β).frobenius (Pi.single j 1) i = _
          rw [rankTwoUnramifiedPhiModule_frobenius_apply]
          fin_cases i <;> fin_cases j <;> simp
        rw [hmat, Matrix.det_diagonal, Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [v.intVal_mul_of_ne_zero α.ne_zero β.ne_zero, hsum]
      have hHT : ((rankTwoUnramifiedPhiModule p K α β).subobject T hD').hodgeEndpoint = 1 := by
        let eBase : K ⊗[K] T ≃ₗ[K] K ⊗[K] (Fin 2 → K) := eTop.baseChange K K T (Fin 2 → K)
        have hfil : ((rankTwoUnramifiedPhiModule p K α β).subobject T hD').filtration =
            Submodule.pullbackZFiltration eBase.toLinearMap
              (rankTwoUnramifiedPhiModule p K α β).filtration := rfl
        rw [FilteredPhiNModule.hodgeEndpoint_def, hfil,
          Submodule.hodgeEndpoint_pullback_linearEquiv]
        exact rankTwoUnramifiedPhiModule_hodgeEndpoint p K α β
      rw [hNT, hHT]
    · rcases rankTwoUnramifiedPhiModule_proper_stable_lines p K α β hαβ hD' hbot htop with
        rfl | rfl
      · have hne : (![(1 : K), 0] : Fin 2 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
        have hφ : (rankTwoUnramifiedPhiModule p K α β).frobenius ![1, 0] = (α : K) • ![1, 0] := by
          rw [rankTwoUnramifiedPhiModule_frobenius_apply]; ext i; fin_cases i <;> simp
        rw [hodgeEndpoint_subobject_coord_line p K α β ![1, 0] one_ne_zero hD',
          newtonEndpoint_subobject_eigenline p K α β v ![1, 0] hne (α : K) hφ hD']
        exact hα0
      · have hne : (![(0 : K), 1] : Fin 2 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
        have hφ : (rankTwoUnramifiedPhiModule p K α β).frobenius ![0, 1] = (β : K) • ![0, 1] := by
          rw [rankTwoUnramifiedPhiModule_frobenius_apply]; ext i; fin_cases i <;> simp
        rw [hodgeEndpoint_subobject_coord_line p K α β ![0, 1] zero_ne_one hD',
          newtonEndpoint_subobject_eigenline p K α β v ![0, 1] hne (β : K) hφ hD']
        exact hβ0

end ExplicitModules

/-! ### 3. Cyclotomic analytic modules $D \otimes_K K\llbracket X \rrbracket$ -/

section CyclotomicFrobDef

variable {p : ℕ} {K D : Type*} [Field K] [AddCommGroup D] [Module K D]

/-- The cyclotomic Frobenius operator $\Phi_M = \varphi_D \otimes \varphi$ on
$D \otimes_K K\llbracket X \rrbracket$. -/
def cyclotomicFrob (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) :
    D ⊗[K] K⟦X⟧ →ₗ[K] D ⊗[K] K⟦X⟧ :=
  TensorProduct.map M.frobenius.toLinearMap (frobSeries p K).toLinearMap

@[simp]
theorem cyclotomicFrob_tmul (M : FilteredPhiNModule p K (RingEquiv.refl K) K D)
    (d : D) (f : K⟦X⟧) :
    cyclotomicFrob M (d ⊗ₜ[K] f) = M.frobenius d ⊗ₜ[K] frobSeries p K f := by rfl

end CyclotomicFrobDef

section CyclotomicModule

variable {p : ℕ} {K : Type*} [Field K] (D : Type*) [AddCommGroup D] [Module K D]

/-- The cyclotomic group action $\mathrm{id}_D \otimes \sigma_\gamma$ on
$D \otimes_K K\llbracket X \rrbracket$. -/
def cyclotomicGammaAct [BinomialRing K] (γ : K) : D ⊗[K] K⟦X⟧ →ₗ[K] D ⊗[K] K⟦X⟧ :=
  TensorProduct.map LinearMap.id (gammaActSeries K γ).toLinearMap

@[simp]
theorem cyclotomicGammaAct_tmul [BinomialRing K] (γ : K) (d : D) (f : K⟦X⟧) :
    cyclotomicGammaAct D γ (d ⊗ₜ[K] f) = d ⊗ₜ[K] gammaActSeries K γ f := by rfl

/-- The cyclotomic differential operator $\partial = \mathrm{id}_D \otimes (1 + X)\frac{d}{dX}$
on $D \otimes_K K\llbracket X \rrbracket$. -/
def cyclotomicPartial : D ⊗[K] K⟦X⟧ →ₗ[K] D ⊗[K] K⟦X⟧ :=
  TensorProduct.map LinearMap.id (PowerSeries.mahlerDerivation K).toLinearMap

@[simp]
theorem cyclotomicPartial_tmul (d : D) (f : K⟦X⟧) :
    cyclotomicPartial D (d ⊗ₜ[K] f) = d ⊗ₜ[K] PowerSeries.mahlerDerivation K f := by rfl

/-- The cyclotomic Mellin-Euler operator $\nabla = \mathrm{id}_D \otimes (\log(1+X)\partial)$ on
$D \otimes_K K\llbracket X \rrbracket$. -/
def cyclotomicNabla [Algebra ℚ K] : D ⊗[K] K⟦X⟧ →ₗ[K] D ⊗[K] K⟦X⟧ :=
  TensorProduct.map LinearMap.id (mellinNabla K)

@[simp]
theorem cyclotomicNabla_tmul [Algebra ℚ K] (d : D) (f : K⟦X⟧) :
    cyclotomicNabla D (d ⊗ₜ[K] f) = d ⊗ₜ[K] mellinNabla K f := by rfl

/-- The height-$h$ Berger-Perrin-Riou differential operator
$\Delta_h = \mathrm{id}_D \otimes \prod_{i=0}^{h-1}(\nabla - i)$ on
$D \otimes_K K\llbracket X \rrbracket$. -/
def cyclotomicDelta [Algebra ℚ K] (h : ℕ) : D ⊗[K] K⟦X⟧ →ₗ[K] D ⊗[K] K⟦X⟧ :=
  TensorProduct.map LinearMap.id (mellinDelta K h)

@[simp]
theorem cyclotomicDelta_tmul [Algebra ℚ K] (h : ℕ) (d : D) (f : K⟦X⟧) :
    cyclotomicDelta D h (d ⊗ₜ[K] f) = d ⊗ₜ[K] mellinDelta K h f := by rfl

/-- The logarithmic coordinate $K$-linear isomorphism
$\mathrm{id}_D \otimes \Phi_{\exp} : D \otimes_K K\llbracket X \rrbracket \simeq_K
D \otimes_K K\llbracket X \rrbracket$. -/
def cyclotomicExpCoord [Algebra ℚ K] : D ⊗[K] K⟦X⟧ ≃ₗ[K] D ⊗[K] K⟦X⟧ :=
  TensorProduct.congr (LinearEquiv.refl K D) (expCoordEquiv K).toLinearEquiv

@[simp]
theorem cyclotomicExpCoord_tmul [Algebra ℚ K] (d : D) (f : K⟦X⟧) :
    cyclotomicExpCoord D (d ⊗ₜ[K] f) = d ⊗ₜ[K] expCoordEquiv K f := by rfl

@[simp]
theorem cyclotomicExpCoord_symm_tmul [Algebra ℚ K] (d : D) (f : K⟦X⟧) :
    (cyclotomicExpCoord D).symm (d ⊗ₜ[K] f) = d ⊗ₜ[K] (expCoordEquiv K).symm f := by rfl

/-- Evaluation at $X = 0$ on $D \otimes_K K\llbracket X \rrbracket$, mapping
$d \otimes f \mapsto f(0) \cdot d$. -/
def cyclotomicEvalZero : D ⊗[K] K⟦X⟧ →ₗ[K] D :=
  (TensorProduct.rid K D).toLinearMap ∘ₗ TensorProduct.map LinearMap.id (PowerSeries.coeff 0)

@[simp]
theorem cyclotomicEvalZero_tmul (d : D) (f : K⟦X⟧) :
    cyclotomicEvalZero D (d ⊗ₜ[K] f) = PowerSeries.constantCoeff f • d := by
  change PowerSeries.coeff 0 f • d = _; rw [PowerSeries.coeff_zero_eq_constantCoeff]

/-- The $n$-th logarithmic Taylor coefficient map $D \otimes_K K\llbracket X \rrbracket \to_K D$,
sending $d \otimes f \mapsto ([t^n]\,\Phi_{\exp}(f)) \cdot d$. -/
def cyclotomicLogCoeff [Algebra ℚ K] (n : ℕ) : D ⊗[K] K⟦X⟧ →ₗ[K] D :=
  (TensorProduct.rid K D).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (PowerSeries.coeff n ∘ₗ (expCoordEquiv K).toLinearMap)

@[simp]
theorem cyclotomicLogCoeff_tmul [Algebra ℚ K] (n : ℕ) (d : D) (f : K⟦X⟧) :
    cyclotomicLogCoeff D n (d ⊗ₜ[K] f) = PowerSeries.coeff n (expCoordEquiv K f) • d := by rfl

private theorem iterate_cyclotomicPartial_tmul (k : ℕ) (d : D) (f : K⟦X⟧) :
    (cyclotomicPartial D)^[k] (d ⊗ₜ[K] f) = d ⊗ₜ[K] (PowerSeries.mahlerDerivation K)^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, cyclotomicPartial_tmul, Function.iterate_succ_apply']

private theorem iterate_cyclotomicPartial_add (k : ℕ) (x y : D ⊗[K] K⟦X⟧) :
    (cyclotomicPartial D)^[k] (x + y) =
      (cyclotomicPartial D)^[k] x + (cyclotomicPartial D)^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

/-- Commutation between $\partial^k$ and $\Phi_M$:
$\partial^k \circ \Phi_M = p^k \cdot \Phi_M \circ \partial^k$. -/
theorem cyclotomicPartial_comp_frob [Algebra ℚ K]
    (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (k : ℕ) (g : D ⊗[K] K⟦X⟧) :
    (cyclotomicPartial D)^[k] (cyclotomicFrob M g) =
      ((p : K) ^ k) • cyclotomicFrob M ((cyclotomicPartial D)^[k] g) := by
  induction g using TensorProduct.inductionOn with
  | tmul d f =>
    rw [cyclotomicFrob_tmul, iterate_cyclotomicPartial_tmul, iterate_cyclotomicPartial_tmul,
      iterate_mahlerDerivation_frobSeries, TensorProduct.tmul_smul, cyclotomicFrob_tmul]
  | add x y ihx ihy =>
    rw [map_add, iterate_cyclotomicPartial_add, ihx, ihy, iterate_cyclotomicPartial_add, map_add,
      smul_add]

/-- Differential twist compatibility: $\partial^k \circ \Phi_{M(k)} = \Phi_M \circ \partial^k$. -/
theorem cyclotomicPartial_comp_frob_tateTwist [Algebra ℚ K]
    (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (k : ℕ) (hp : (p : K) ≠ 0)
    (g : D ⊗[K] K⟦X⟧) :
    (cyclotomicPartial D)^[k] (cyclotomicFrob (tateTwist M (k : ℤ) hp) g) =
      cyclotomicFrob M ((cyclotomicPartial D)^[k] g) := by
  rw [cyclotomicPartial_comp_frob]
  induction g using TensorProduct.inductionOn with
  | tmul d f =>
    rw [iterate_cyclotomicPartial_tmul, cyclotomicFrob_tmul, cyclotomicFrob_tmul,
      tateTwist_frobenius_apply, TensorProduct.smul_tmul', smul_smul, zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (pow_ne_zero k hp), one_smul]
  | add x y ihx ihy =>
    rw [iterate_cyclotomicPartial_add, map_add, smul_add, map_add, ihx, ihy]

/-- Commutation between $\partial^k$ and $\sigma_\gamma$:
$\partial^k \circ \sigma_\gamma = \gamma^k \cdot \sigma_\gamma \circ \partial^k$. -/
theorem cyclotomicPartial_comp_gammaAct [Algebra ℚ K] [BinomialRing K] (γ : K) (k : ℕ)
    (g : D ⊗[K] K⟦X⟧) :
    (cyclotomicPartial D)^[k] (cyclotomicGammaAct D γ g) =
      (γ ^ k) • cyclotomicGammaAct D γ ((cyclotomicPartial D)^[k] g) := by
  induction g using TensorProduct.inductionOn with
  | tmul d f =>
    rw [cyclotomicGammaAct_tmul, iterate_cyclotomicPartial_tmul, iterate_cyclotomicPartial_tmul,
      iterate_mahlerDerivation_gammaActSeries, TensorProduct.tmul_smul, cyclotomicGammaAct_tmul]
  | add x y ihx ihy =>
    rw [map_add, iterate_cyclotomicPartial_add, ihx, ihy, iterate_cyclotomicPartial_add, map_add,
      smul_add]

/-- $\Delta_h$ commutes identically with the cyclotomic Frobenius $\Phi_M$. -/
theorem cyclotomicDelta_comm_frob [Algebra ℚ K]
    (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (h : ℕ) (g : D ⊗[K] K⟦X⟧) :
    cyclotomicDelta D h (cyclotomicFrob M g) = cyclotomicFrob M (cyclotomicDelta D h g) := by
  induction g using TensorProduct.inductionOn with
  | tmul d f =>
    rw [cyclotomicFrob_tmul, cyclotomicDelta_tmul, cyclotomicDelta_tmul, cyclotomicFrob_tmul,
      mellinDelta_frobSeries]
  | add x y ihx ihy => simp only [map_add, ihx, ihy]

/-- $\Delta_h$ commutes identically with the cyclotomic group action $\sigma_\gamma$. -/
theorem cyclotomicDelta_comm_gammaAct [Algebra ℚ K] [BinomialRing K] (γ : K) (h : ℕ)
    (g : D ⊗[K] K⟦X⟧) :
    cyclotomicDelta D h (cyclotomicGammaAct D γ g) =
      cyclotomicGammaAct D γ (cyclotomicDelta D h g) := by
  induction g using TensorProduct.inductionOn with
  | tmul d f =>
    rw [cyclotomicGammaAct_tmul, cyclotomicDelta_tmul, cyclotomicDelta_tmul,
      cyclotomicGammaAct_tmul, mellinDelta_gammaActSeries]
  | add x y ihx ihy => simp only [map_add, ihx, ihy]

/-- Action of $\Phi_M$ on logarithmic Taylor coefficients:
$[t^n]\,\Phi_M(g) = p^n \cdot \varphi_D([t^n]\,g)$. -/
theorem cyclotomicLogCoeff_frob [Algebra ℚ K]
    (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (n : ℕ) (g : D ⊗[K] K⟦X⟧) :
    cyclotomicLogCoeff D n (cyclotomicFrob M g) =
      ((p : K) ^ n) • M.frobenius (cyclotomicLogCoeff D n g) := by
  induction g using TensorProduct.inductionOn with
  | tmul d f =>
    rw [cyclotomicFrob_tmul, cyclotomicLogCoeff_tmul, cyclotomicLogCoeff_tmul,
      expCoordEquiv_frobSeries, PowerSeries.coeff_rescale, frobenius_smul, smul_smul]
  | add x y ihx ihy => simp only [map_add, ihx, ihy, smul_add]

/-- Action of $\sigma_\gamma$ on logarithmic Taylor coefficients:
$[t^n]\,\sigma_\gamma(g) = \gamma^n \cdot [t^n]\,g$. -/
theorem cyclotomicLogCoeff_gammaAct [Algebra ℚ K] [BinomialRing K] (γ : K) (n : ℕ)
    (g : D ⊗[K] K⟦X⟧) :
    cyclotomicLogCoeff D n (cyclotomicGammaAct D γ g) = (γ ^ n) • cyclotomicLogCoeff D n g := by
  induction g using TensorProduct.inductionOn with
  | tmul d f =>
    rw [cyclotomicGammaAct_tmul, cyclotomicLogCoeff_tmul, cyclotomicLogCoeff_tmul,
      expCoordEquiv_gammaActSeries, PowerSeries.coeff_rescale, smul_smul]
  | add x y ihx ihy => simp only [map_add, ihx, ihy, smul_add]

/-- Action of $\nabla$ on logarithmic Taylor coefficients: $[t^n]\,\nabla(g) = n \cdot [t^n]\,g$. -/
theorem cyclotomicLogCoeff_nabla [Algebra ℚ K] (n : ℕ) (g : D ⊗[K] K⟦X⟧) :
    cyclotomicLogCoeff D n (cyclotomicNabla D g) = (n : K) • cyclotomicLogCoeff D n g := by
  induction g using TensorProduct.inductionOn with
  | tmul d f =>
    rw [cyclotomicNabla_tmul, cyclotomicLogCoeff_tmul, cyclotomicLogCoeff_tmul,
      coeff_expCoordEquiv_mellinNabla, smul_smul]
  | add x y ihx ihy => simp only [map_add, ihx, ihy, smul_add]

/-- Action of $\Delta_h$ on logarithmic Taylor coefficients:
$[t^n]\,\Delta_h(g) = n^{\underline{h}} \cdot [t^n]\,g$. -/
theorem cyclotomicLogCoeff_delta [Algebra ℚ K] (h n : ℕ) (g : D ⊗[K] K⟦X⟧) :
    cyclotomicLogCoeff D n (cyclotomicDelta D h g) =
      (n.descFactorial h : K) • cyclotomicLogCoeff D n g := by
  induction g using TensorProduct.inductionOn with
  | tmul d f =>
    rw [cyclotomicDelta_tmul, cyclotomicLogCoeff_tmul, cyclotomicLogCoeff_tmul,
      coeff_expCoordEquiv_mellinDelta, smul_smul]
  | add x y ihx ihy => simp only [map_add, ihx, ihy, smul_add]

/-- Vanishing of the first $h$ logarithmic Taylor coefficients of $\Delta_h(g)$. -/
theorem cyclotomicLogCoeff_delta_eq_zero_of_lt [Algebra ℚ K] (h n : ℕ) (hn : n < h)
    (g : D ⊗[K] K⟦X⟧) : cyclotomicLogCoeff D n (cyclotomicDelta D h g) = 0 := by
  rw [cyclotomicLogCoeff_delta, Nat.descFactorial_eq_zero_iff_lt.mpr hn, Nat.cast_zero, zero_smul]

private theorem constantCoeff_iterate_derivative {A : Type*} [CommRing A] :
    ∀ (k : ℕ) (h : A⟦X⟧),
      PowerSeries.constantCoeff ((d⁄dX)^[k] h) = (k.factorial : A) * PowerSeries.coeff k h
  | 0, h => by simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | k + 1, h => by
    rw [Function.iterate_succ_apply, constantCoeff_iterate_derivative k (d⁄dX h),
      PowerSeries.coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- Taylor extraction identity: evaluating $\partial^k g$ at $X = 0$ yields $k! \cdot [t^k]\,g$. -/
theorem cyclotomicEvalZero_iterate_partial [Algebra ℚ K] (k : ℕ) (g : D ⊗[K] K⟦X⟧) :
    cyclotomicEvalZero D ((cyclotomicPartial D)^[k] g) =
      (k.factorial : K) • cyclotomicLogCoeff D k g := by
  induction g using TensorProduct.inductionOn with
  | tmul d f =>
    rw [iterate_cyclotomicPartial_tmul, cyclotomicEvalZero_tmul, cyclotomicLogCoeff_tmul,
      ← constantCoeff_expCoordEquiv, expCoordEquiv_iterate_mahlerDerivation,
      constantCoeff_iterate_derivative, smul_smul]
  | add x y ihx ihy =>
    rw [iterate_cyclotomicPartial_add, map_add, map_add, ihx, ihy, smul_add]

end CyclotomicModule

section BoundedPadicOperators

variable {p : ℕ} [Fact p.Prime] {D : Type*} [AddCommGroup D] [Module ℚ_[p] D]

/-- Cyclotomic Frobenius $\Phi = \varphi_D \otimes \varphi$ on
$D \otimes_{\mathbb{Q}_p} \Lambda_{\mathbb{Q}_p}$. -/
def cyclotomicFrobBounded (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D) :
    D ⊗[ℚ_[p]] boundedSeriesSubalgebra ℚ_[p] →ₗ[ℚ_[p]]
      D ⊗[ℚ_[p]] boundedSeriesSubalgebra ℚ_[p] :=
  TensorProduct.map M.frobenius.toLinearMap (frobSeriesBounded p).toLinearMap

@[simp]
theorem cyclotomicFrobBounded_tmul (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (d : D) (f : boundedSeriesSubalgebra ℚ_[p]) :
    cyclotomicFrobBounded M (d ⊗ₜ[ℚ_[p]] f) =
      M.frobenius d ⊗ₜ[ℚ_[p]] frobSeriesBounded p f := by rfl

/-- Left-inverse operator $\Psi = \varphi_D^{-1} \otimes \psi$ on
$D \otimes_{\mathbb{Q}_p} \Lambda_{\mathbb{Q}_p}$. -/
def cyclotomicPsiBounded (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D) :
    D ⊗[ℚ_[p]] boundedSeriesSubalgebra ℚ_[p] →ₗ[ℚ_[p]]
      D ⊗[ℚ_[p]] boundedSeriesSubalgebra ℚ_[p] :=
  TensorProduct.map M.frobenius.symm.toLinearMap (psiSeriesBounded p)

@[simp]
theorem cyclotomicPsiBounded_tmul (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (d : D) (f : boundedSeriesSubalgebra ℚ_[p]) :
    cyclotomicPsiBounded M (d ⊗ₜ[ℚ_[p]] f) =
      M.frobenius.symm d ⊗ₜ[ℚ_[p]] psiSeriesBounded p f := by rfl

/-- Mellin projection $1 - \Phi \circ \Psi$ on $D \otimes_{\mathbb{Q}_p} \Lambda_{\mathbb{Q}_p}$. -/
def cyclotomicMellinProjBounded (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D) :
    D ⊗[ℚ_[p]] boundedSeriesSubalgebra ℚ_[p] →ₗ[ℚ_[p]]
      D ⊗[ℚ_[p]] boundedSeriesSubalgebra ℚ_[p] :=
  LinearMap.id - cyclotomicFrobBounded M ∘ₗ cyclotomicPsiBounded M

theorem cyclotomicMellinProjBounded_apply
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (x : D ⊗[ℚ_[p]] boundedSeriesSubalgebra ℚ_[p]) :
    cyclotomicMellinProjBounded M x =
      x - cyclotomicFrobBounded M (cyclotomicPsiBounded M x) := by rfl

/-- Left-inverse identity $\Psi \circ \Phi = \mathrm{id}$ on
$D \otimes_{\mathbb{Q}_p} \Lambda_{\mathbb{Q}_p}$. -/
@[simp]
theorem cyclotomicPsiBounded_frobBounded
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (x : D ⊗[ℚ_[p]] boundedSeriesSubalgebra ℚ_[p]) :
    cyclotomicPsiBounded M (cyclotomicFrobBounded M x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul d f =>
    rw [cyclotomicFrobBounded_tmul, cyclotomicPsiBounded_tmul, LinearEquiv.symm_apply_apply,
      psiSeriesBounded_frobSeriesBounded]
  | add u v ihu ihv => simp only [map_add, ihu, ihv]

/-- Fundamental Perrin-Riou $\Psi$-invariance criterion: if $(1 - \Phi)(G) = g$ and $\Psi(g) = 0$,
then $\Psi(G) = G$. -/
theorem cyclotomicPsiBounded_eq_self_of_one_sub_frob
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    {G g : D ⊗[ℚ_[p]] boundedSeriesSubalgebra ℚ_[p]}
    (hEq : G - cyclotomicFrobBounded M G = g) (hg : cyclotomicPsiBounded M g = 0) :
    cyclotomicPsiBounded M G = G := by
  have h := congrArg (cyclotomicPsiBounded M) hEq
  rwa [map_sub, cyclotomicPsiBounded_frobBounded, hg, sub_eq_zero] at h

end BoundedPadicOperators

/-! ### 4. Exact Euler factors and Perrin-Riou adjoint-inverse duality -/

section EulerFactors

variable {p : ℕ} {K D : Type*} [Field K] [AddCommGroup D] [Module K D]

/-- The positive Euler factor operator $\mathrm{id} - p^k \varphi_D$ on $D$. -/
def eulerFactorPos (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (k : ℤ) : D →ₗ[K] D :=
  LinearMap.id - ((p : K) ^ k) • frobLin M

@[simp]
theorem eulerFactorPos_apply (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (k : ℤ) (v : D) :
    eulerFactorPos M k v = v - (p : K) ^ k • M.frobenius v := by rfl

/-- The dual Euler factor operator $\mathrm{id} - p^{-1 - k} \varphi_D^{-1}$ on $D$. -/
def eulerFactorDual (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (k : ℤ) : D →ₗ[K] D :=
  LinearMap.id - ((p : K) ^ (-1 - k)) • frobSymmLin M

@[simp]
theorem eulerFactorDual_apply (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (k : ℤ) (v : D) :
    eulerFactorDual M k v = v - (p : K) ^ (-1 - k) • M.frobenius.symm v := by rfl

/-- Tate-twist shift for positive Euler factors: $1 - \varphi_{M(j)} = 1 - p^{-j} \varphi_D$. -/
theorem eulerFactorPos_tateTwist (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (j : ℤ)
    (hp : (p : K) ≠ 0) :
    eulerFactorPos (tateTwist M j hp) 0 = eulerFactorPos M (-j) := by
  ext v
  simp only [eulerFactorPos_apply, zpow_zero, one_smul, tateTwist_frobenius_apply]

/-- The Perrin-Riou local Euler factor operator at twist $j \in \mathbb{Z}$:
$(1 - p^{-1} \varphi_{M(j)}^{-1}) \circ (1 - \varphi_{M(j)})^{-1}$. -/
def perrinRiouEulerOp (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (j : ℤ)
    (hp : (p : K) ≠ 0) (hbij : Function.Bijective (eulerFactorPos (tateTwist M j hp) 0)) :
    D →ₗ[K] D :=
  eulerFactorDual (tateTwist M j hp) 0 ∘ₗ (LinearEquiv.ofBijective _ hbij).symm.toLinearMap

theorem perrinRiouEulerOp_def (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (j : ℤ)
    (hp : (p : K) ≠ 0) (hbij : Function.Bijective (eulerFactorPos (tateTwist M j hp) 0)) :
    perrinRiouEulerOp M j hp hbij =
      eulerFactorDual (tateTwist M j hp) 0 ∘ₗ
        (LinearEquiv.ofBijective _ hbij).symm.toLinearMap := by
  rfl

/-- Exact eigenvector evaluation of `perrinRiouEulerOp`: if $\varphi_D(v) = \alpha v$, then
$(1 - p^{-1} \varphi_{M(j)}^{-1})(1 - \varphi_{M(j)})^{-1} v =
\frac{1 - p^{j - 1} \alpha^{-1}}{1 - p^{-j} \alpha} \cdot v$. -/
theorem perrinRiouEulerOp_eigenvector (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (j : ℤ)
    (hp : (p : K) ≠ 0) (hbij : Function.Bijective (eulerFactorPos (tateTwist M j hp) 0))
    {v : D} {α : K} (hv : M.frobenius v = α • v) :
    perrinRiouEulerOp M j hp hbij v =
      ((1 - (p : K) ^ (j - 1) * α⁻¹) / (1 - (p : K) ^ (-j) * α)) • v := by
  by_cases hv0 : v = 0
  · subst hv0; simp
  · have hα0 : α ≠ 0 := fun h0 ↦
      hv0 (M.frobenius.injective ((by rwa [h0, zero_smul] at hv : M.frobenius v = 0).trans
        (map_zero M.frobenius).symm))
    have hA : eulerFactorPos (tateTwist M j hp) 0 v = (1 - (p : K) ^ (-j) * α) • v := by
      simp only [eulerFactorPos_apply, zpow_zero, one_smul, tateTwist_frobenius_apply, hv,
        smul_smul, sub_smul, one_mul]
    have hdenom : 1 - (p : K) ^ (-j) * α ≠ 0 := fun h0 ↦
      hv0 (hbij.1 ((by rwa [h0, zero_smul] at hA : eulerFactorPos (tateTwist M j hp) 0 v = 0).trans
        (map_zero _).symm))
    have hinv_v : (LinearEquiv.ofBijective _ hbij).symm v = (1 - (p : K) ^ (-j) * α)⁻¹ • v := by
      apply (LinearEquiv.ofBijective _ hbij).injective
      rw [LinearEquiv.apply_symm_apply, map_smul]
      change v = (1 - (p : K) ^ (-j) * α)⁻¹ • (eulerFactorPos (tateTwist M j hp) 0 v)
      rw [hA, smul_smul, inv_mul_cancel₀ hdenom, one_smul]
    have hsymm_v : M.frobenius.symm v = α⁻¹ • v := M.frobenius.injective (by
      rw [LinearEquiv.apply_symm_apply, frobenius_smul, hv, smul_smul, inv_mul_cancel₀ hα0,
        one_smul])
    have hB : eulerFactorDual (tateTwist M j hp) 0 v = (1 - (p : K) ^ (j - 1) * α⁻¹) • v := by
      simp only [eulerFactorDual_apply, sub_zero, zpow_neg_one, tateTwist_frobenius_symm_apply,
        frobenius_symm_smul, hsymm_v, smul_smul, sub_smul, one_smul]
      congr 2; rw [sub_eq_add_neg, zpow_add₀ hp, zpow_neg_one]; ring
    change eulerFactorDual (tateTwist M j hp) 0 ((LinearEquiv.ofBijective _ hbij).symm v) = _
    rw [hinv_v, map_smul, hB, smul_smul, div_eq_inv_mul]

/-- **Exact adjoint-inverse duality of Perrin-Riou Euler factors**: under Cartier-Tate duality
$M \mapsto M^*(1)$, $\langle E_{M^*(1), -j}(\ell), E_{M, j}(v) \rangle =
  \langle \ell, v \rangle$. -/
theorem tateDualPhiModule_eulerOp_adjoint [FiniteDimensional K D]
    (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (j : ℤ) (hp : (p : K) ≠ 0)
    (hbij : Function.Bijective (eulerFactorPos (tateTwist M j hp) 0))
    (hbijDual : Function.Bijective (eulerFactorPos (tateTwist (tateDualPhiModule M hp) (-j) hp) 0))
    (ℓ : Module.Dual K D) (v : D) :
    (perrinRiouEulerOp (tateDualPhiModule M hp) (-j) hp hbijDual ℓ)
      (perrinRiouEulerOp M j hp hbij v) = ℓ v := by
  let A : D →ₗ[K] D := eulerFactorPos (tateTwist M j hp) 0
  let B : D →ₗ[K] D := eulerFactorDual (tateTwist M j hp) 0
  let eA := LinearEquiv.ofBijective A hbij
  let AD : Module.Dual K D →ₗ[K] Module.Dual K D :=
    eulerFactorPos (tateTwist (tateDualPhiModule M hp) (-j) hp) 0
  let eAD := LinearEquiv.ofBijective AD hbijDual
  have hAD_eq : ∀ (μ : Module.Dual K D) (x : D), AD μ x = μ (B x) := fun μ x ↦ by
    simp only [AD, B, eulerFactorPos_apply, eulerFactorDual_apply, zpow_zero, one_smul, sub_zero,
      zpow_neg_one, tateTwist_frobenius_apply, tateDualPhiModule_frobenius_apply,
      tateTwist_frobenius_symm_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
      frobenius_symm_smul, smul_eq_mul, neg_neg]
    ring
  have hBD_eq : ∀ (μ : Module.Dual K D) (x : D),
      eulerFactorDual (tateTwist (tateDualPhiModule M hp) (-j) hp) 0 μ x = μ (A x) := fun μ x ↦ by
    simp only [A, eulerFactorPos_apply, eulerFactorDual_apply, zpow_zero, one_smul, sub_zero,
      zpow_neg_one, tateTwist_frobenius_symm_apply, tateDualPhiModule_frobenius_symm_apply,
      tateTwist_frobenius_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
      smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]
  have hcomm : ∀ x : D, A (B x) = B (A x) := fun x ↦ by
    simp only [A, B, eulerFactorPos_apply, eulerFactorDual_apply, zpow_zero, one_smul, sub_zero,
      zpow_neg_one, tateTwist_frobenius_apply, tateTwist_frobenius_symm_apply, map_sub, map_smul,
      frobenius_symm_smul, smul_sub, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
    have h1 : (p : K) ^ (-j) • ((p : K)⁻¹ • ((p : K) ^ j • x)) = (p : K)⁻¹ • x := by
      rw [smul_smul, smul_smul, mul_comm ((p : K) ^ (-j) * (p : K)⁻¹), ← mul_assoc,
        ← zpow_add₀ hp, add_neg_cancel, zpow_zero, one_mul]
    have h2 : (p : K)⁻¹ • ((p : K) ^ j • ((p : K) ^ (-j) • x)) = (p : K)⁻¹ • x := by
      rw [smul_smul, smul_smul, mul_assoc, ← zpow_add₀ hp, add_neg_cancel, zpow_zero, mul_one]
    rw [h1, h2]; abel
  change eulerFactorDual (tateTwist (tateDualPhiModule M hp) (-j) hp) 0
      (eAD.symm ℓ) (B (eA.symm v)) = ℓ v
  rw [hBD_eq, hcomm, ← hAD_eq]
  have hℓ : AD (eAD.symm ℓ) = ℓ := eAD.apply_symm_apply ℓ
  have hv : A (eA.symm v) = v := eA.apply_symm_apply v
  rw [hℓ, hv]

end EulerFactors

/-! ### 5. Exact inversion operator $(1 - \Phi)^{-1}$ on $D \otimes_K K\llbracket X \rrbracket$ -/

section OneSubFrobInv

variable {p : ℕ} {K D : Type*} [Field K] [Algebra ℚ K]
  [AddCommGroup D] [Module K D] [FiniteDimensional K D]

/-- Extensionality by logarithmic Taylor coefficients on $D \otimes_K K\llbracket X \rrbracket$
for finite-dimensional $D$. -/
theorem cyclotomicLogCoeff_ext {g₁ g₂ : D ⊗[K] K⟦X⟧}
    (h : ∀ n : ℕ, cyclotomicLogCoeff D n g₁ = cyclotomicLogCoeff D n g₂) : g₁ = g₂ := by
  let b := Module.finBasis K D
  have hrec : ∀ g : D ⊗[K] K⟦X⟧,
      (∑ i : Fin (Module.finrank K D), b i ⊗ₜ[K]
        (expCoordEquiv K).symm (PowerSeries.mk fun n ↦ b.repr (cyclotomicLogCoeff D n g) i)) =
          g := fun g ↦ by
    induction g using TensorProduct.inductionOn with
    | tmul d f =>
      have hterm : ∀ i : Fin (Module.finrank K D),
          (expCoordEquiv K).symm (PowerSeries.mk fun n ↦
            b.repr (cyclotomicLogCoeff D n (d ⊗ₜ[K] f)) i) = (b.repr d i) • f := fun i ↦ by
        have hser : (PowerSeries.mk fun n ↦ b.repr (cyclotomicLogCoeff D n (d ⊗ₜ[K] f)) i) =
            (b.repr d i) • expCoordEquiv K f := by
          ext n; rw [PowerSeries.coeff_mk, cyclotomicLogCoeff_tmul, map_smul, Finsupp.smul_apply,
            smul_eq_mul, PowerSeries.coeff_smul, smul_eq_mul, mul_comm]
        rw [hser, map_smul, AlgEquiv.symm_apply_apply]
      simp_rw [hterm, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, b.sum_repr]
    | add x y ihx ihy =>
      have hadd : ∀ i : Fin (Module.finrank K D),
          (PowerSeries.mk fun n ↦ b.repr (cyclotomicLogCoeff D n (x + y)) i) =
          (PowerSeries.mk fun n ↦ b.repr (cyclotomicLogCoeff D n x) i) +
          (PowerSeries.mk fun n ↦ b.repr (cyclotomicLogCoeff D n y) i) := fun i ↦ by ext n; simp
      simp_rw [hadd, map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]; rw [ihx, ihy]
  rw [← hrec g₁, ← hrec g₂]; simp_rw [h]

/-- The exact formal inversion operator $(1 - \Phi_M)^{-1}$ on
$D \otimes_K K\llbracket X \rrbracket$, mapping $[t^n]\,g \mapsto (1 - p^n
\varphi_D)^{-1}([t^n]\,g)$
for $n \ge h$ and $0$ for $n < h$. -/
def oneSubFrobInv (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (h : ℕ)
    (hinv : ∀ n ≥ h, Function.Bijective (eulerFactorPos M (n : ℤ))) :
    D ⊗[K] K⟦X⟧ →ₗ[K] D ⊗[K] K⟦X⟧ :=
  let b := Module.finBasis K D
  let coeffMap : ℕ → (D ⊗[K] K⟦X⟧ →ₗ[K] D) := fun n ↦
    if hn : h ≤ n then
      (LinearEquiv.ofBijective _ (hinv n hn)).symm.toLinearMap ∘ₗ cyclotomicLogCoeff D n
    else 0
  ∑ i : Fin (Module.finrank K D),
    { toFun := fun g ↦
        b i ⊗ₜ[K] (expCoordEquiv K).symm (PowerSeries.mk fun n ↦ b.repr (coeffMap n g) i)
      map_add' := fun x y ↦ by
        have hmk : (PowerSeries.mk fun n ↦ b.repr (coeffMap n (x + y)) i) =
            (PowerSeries.mk fun n ↦ b.repr (coeffMap n x) i) +
            (PowerSeries.mk fun n ↦ b.repr (coeffMap n y) i) := by ext n; simp
        rw [hmk, map_add, TensorProduct.tmul_add]
      map_smul' := fun c x ↦ by
        have hmk : (PowerSeries.mk fun n ↦ b.repr (coeffMap n (c • x)) i) =
            c • (PowerSeries.mk fun n ↦ b.repr (coeffMap n x) i) := by ext n; simp
        rw [hmk, map_smul, TensorProduct.tmul_smul, RingHom.id_apply] }

/-- Exact logarithmic Taylor coefficients of `oneSubFrobInv` in degrees $n \ge h$. -/
theorem cyclotomicLogCoeff_oneSubFrobInv_of_ge
    (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (h : ℕ)
    (hinv : ∀ n ≥ h, Function.Bijective (eulerFactorPos M (n : ℤ)))
    {n : ℕ} (hn : h ≤ n) (g : D ⊗[K] K⟦X⟧) :
    cyclotomicLogCoeff D n (oneSubFrobInv M h hinv g) =
      (LinearEquiv.ofBijective _ (hinv n hn)).symm (cyclotomicLogCoeff D n g) := by
  let b := Module.finBasis K D
  dsimp only [oneSubFrobInv]
  rw [LinearMap.sum_apply, map_sum]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, cyclotomicLogCoeff_tmul, AlgEquiv.apply_symm_apply,
    PowerSeries.coeff_mk, dite_eq_left hn, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact b.sum_repr _

/-- Vanishing of logarithmic Taylor coefficients of `oneSubFrobInv` in degrees $n < h$. -/
theorem cyclotomicLogCoeff_oneSubFrobInv_of_lt
    (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (h : ℕ)
    (hinv : ∀ n ≥ h, Function.Bijective (eulerFactorPos M (n : ℤ)))
    {n : ℕ} (hn : n < h) (g : D ⊗[K] K⟦X⟧) :
    cyclotomicLogCoeff D n (oneSubFrobInv M h hinv g) = 0 := by
  dsimp only [oneSubFrobInv]
  rw [LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [LinearMap.coe_mk, AddHom.coe_mk, cyclotomicLogCoeff_tmul, AlgEquiv.apply_symm_apply,
    PowerSeries.coeff_mk, dite_eq_right (not_le.mpr hn), LinearMap.zero_apply, map_zero,
    Finsupp.zero_apply, zero_smul]

/-- **Exact solution property**: whenever $[t^n]\,g = 0$ for all $n < h$,
$(1 - \Phi_M)(\mathrm{oneSubFrobInv}\,M\,h\,g) = g$. -/
theorem one_sub_frob_oneSubFrobInv (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (h : ℕ)
    (hinv : ∀ n ≥ h, Function.Bijective (eulerFactorPos M (n : ℤ)))
    {g : D ⊗[K] K⟦X⟧} (hg : ∀ n < h, cyclotomicLogCoeff D n g = 0) :
    oneSubFrobInv M h hinv g - cyclotomicFrob M (oneSubFrobInv M h hinv g) = g := by
  apply cyclotomicLogCoeff_ext; intro n
  rw [map_sub, cyclotomicLogCoeff_frob]
  by_cases hn : h ≤ n
  · rw [cyclotomicLogCoeff_oneSubFrobInv_of_ge M h hinv hn g]
    have h1 := (LinearEquiv.ofBijective _ (hinv n hn)).apply_symm_apply (cyclotomicLogCoeff D n g)
    simpa only [LinearEquiv.ofBijective_apply, eulerFactorPos_apply, zpow_natCast] using h1
  · have hlt : n < h := not_le.mp hn
    rw [cyclotomicLogCoeff_oneSubFrobInv_of_lt M h hinv hlt g, map_zero, smul_zero, sub_zero,
      hg n hlt]

/-- **Uniqueness of solutions to $(1 - \Phi_M)(G) = g$** with vanishing order-$< h$ logarithmic
Taylor coefficients. -/
theorem oneSubFrobInv_unique (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (h : ℕ)
    (hinv : ∀ n ≥ h, Function.Bijective (eulerFactorPos M (n : ℤ)))
    {G g : D ⊗[K] K⟦X⟧} (hEq : G - cyclotomicFrob M G = g)
    (hG : ∀ n < h, cyclotomicLogCoeff D n G = 0) :
    G = oneSubFrobInv M h hinv g := by
  apply cyclotomicLogCoeff_ext; intro n
  by_cases hn : h ≤ n
  · rw [cyclotomicLogCoeff_oneSubFrobInv_of_ge M h hinv hn g]
    have hc := congrArg (cyclotomicLogCoeff D n) hEq
    rw [map_sub, cyclotomicLogCoeff_frob] at hc
    refine ((LinearEquiv.ofBijective _ (hinv n hn)).eq_symm_apply).mpr ?_
    simpa only [LinearEquiv.ofBijective_apply, eulerFactorPos_apply, zpow_natCast] using hc
  · rw [cyclotomicLogCoeff_oneSubFrobInv_of_lt M h hinv (not_le.mp hn) g, hG n (not_le.mp hn)]

/-- $\Gamma$-equivariance of `oneSubFrobInv`. -/
theorem oneSubFrobInv_gammaAct [BinomialRing K]
    (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (h : ℕ)
    (hinv : ∀ n ≥ h, Function.Bijective (eulerFactorPos M (n : ℤ)))
    (γ : K) (g : D ⊗[K] K⟦X⟧) :
    oneSubFrobInv M h hinv (cyclotomicGammaAct D γ g) =
      cyclotomicGammaAct D γ (oneSubFrobInv M h hinv g) := by
  apply cyclotomicLogCoeff_ext; intro n
  rw [cyclotomicLogCoeff_gammaAct]
  by_cases hn : h ≤ n
  · rw [cyclotomicLogCoeff_oneSubFrobInv_of_ge M h hinv hn,
      cyclotomicLogCoeff_oneSubFrobInv_of_ge M h hinv hn, cyclotomicLogCoeff_gammaAct, map_smul]
  · rw [cyclotomicLogCoeff_oneSubFrobInv_of_lt M h hinv (not_le.mp hn),
      cyclotomicLogCoeff_oneSubFrobInv_of_lt M h hinv (not_le.mp hn), smul_zero]

/-- **Differential compatibility between heights $h$ and $h + 1$**:
$(1 - \Phi_M)^{-1}(\Delta_{h + 1}(f)) = (\nabla - h)((1 - \Phi_M)^{-1}(\Delta_h(f)))$. -/
theorem oneSubFrobInv_delta_comm_nabla (M : FilteredPhiNModule p K (RingEquiv.refl K) K D) (h : ℕ)
    (hinv : ∀ n ≥ h, Function.Bijective (eulerFactorPos M (n : ℤ)))
    (hinv' : ∀ n ≥ h + 1, Function.Bijective (eulerFactorPos M (n : ℤ)))
    (f : D ⊗[K] K⟦X⟧) :
    oneSubFrobInv M (h + 1) hinv' (cyclotomicDelta D (h + 1) f) =
      (cyclotomicNabla D - (h : K) • LinearMap.id : D ⊗[K] K⟦X⟧ →ₗ[K] D ⊗[K] K⟦X⟧)
        (oneSubFrobInv M h hinv (cyclotomicDelta D h f)) := by
  have hstep : ∀ g : D ⊗[K] K⟦X⟧,
      cyclotomicDelta D (h + 1) g =
        (cyclotomicNabla D - (h : K) • LinearMap.id : D ⊗[K] K⟦X⟧ →ₗ[K] D ⊗[K] K⟦X⟧)
          (cyclotomicDelta D h g) := fun g ↦ by
    induction g using TensorProduct.inductionOn with
    | tmul d u =>
      simp only [cyclotomicDelta_tmul, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, cyclotomicNabla_tmul, mellinDelta_succ, TensorProduct.tmul_sub,
        TensorProduct.tmul_smul]
    | add x y ihx ihy => simp only [map_add, ihx, ihy]
  apply cyclotomicLogCoeff_ext; intro n
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul,
    cyclotomicLogCoeff_nabla]
  by_cases hn1 : h + 1 ≤ n
  · rw [cyclotomicLogCoeff_oneSubFrobInv_of_ge M (h + 1) hinv' hn1,
      cyclotomicLogCoeff_oneSubFrobInv_of_ge M h hinv (Nat.le_of_succ_le hn1),
      hstep f, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul,
      cyclotomicLogCoeff_nabla, ← sub_smul, map_smul, ← sub_smul]
  · rw [cyclotomicLogCoeff_oneSubFrobInv_of_lt M (h + 1) hinv' (not_le.mp hn1)]
    by_cases hnh : n = h
    · subst hnh; rw [sub_self]
    · rw [cyclotomicLogCoeff_oneSubFrobInv_of_lt M h hinv (by omega), smul_zero, smul_zero,
        sub_self]

end OneSubFrobInv

/-! ### 6. Non-vacuity and explicit $p$-adic Euler-factor witnesses -/

section Witnesses

private theorem padic_zpow_ne_one (p : ℕ) [hp : Fact p.Prime] {k : ℤ} (hk : k ≠ 0) :
    (p : ℚ_[p]) ^ k ≠ 1 := by
  intro hEq
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hval := congrArg (Padic.addValuation (p := p)).intVal hEq
  rw [intVal_zpow_of_ne_zero _ hp0 k,
    (AddValuation.isUnramifiedPadicValuation_padic p).intVal_natCast,
    mul_one, AddValuation.intVal_one] at hval
  exact hk hval

private theorem bijective_one_sub_smul_id {K D : Type*} [Field K] [AddCommGroup D] [Module K D]
    {c : K} (hc : 1 - c ≠ 0) :
    Function.Bijective (LinearMap.id - c • LinearMap.id : D →ₗ[K] D) := by
  have hEq : (LinearMap.id - c • LinearMap.id : D →ₗ[K] D) = (1 - c) • LinearMap.id := by
    ext x; simp [sub_smul]
  rw [hEq]
  exact ⟨fun _ _ hxy ↦ smul_right_injective D hc hxy,
    fun y ↦ ⟨(1 - c)⁻¹ • y, by simp [smul_smul, inv_mul_cancel₀ hc]⟩⟩

private theorem bijective_one_sub_rankTwo {p : ℕ} {K : Type*} [Field K] (α β : Kˣ) (j : ℤ)
    (hp : (p : K) ≠ 0)
    (h1 : 1 - (p : K) ^ (-j) * (α : K) ≠ 0) (h2 : 1 - (p : K) ^ (-j) * (β : K) ≠ 0) :
    Function.Bijective
      (eulerFactorPos (tateTwist (rankTwoUnramifiedPhiModule p K α β) j hp) 0) := by
  set a := 1 - (p : K) ^ (-j) * (α : K); set b := 1 - (p : K) ^ (-j) * (β : K)
  have happ : ∀ v : Fin 2 → K,
      eulerFactorPos (tateTwist (rankTwoUnramifiedPhiModule p K α β) j hp) 0 v =
        ![a * v 0, b * v 1] := fun v ↦ by
    simp only [eulerFactorPos_apply, zpow_zero, one_smul, tateTwist_frobenius_apply,
      rankTwoUnramifiedPhiModule_frobenius_apply]
    ext i; fin_cases i <;> simp [a, b, sub_mul, mul_assoc]
  refine ⟨fun u v huv ↦ ?_, fun y ↦ ⟨![a⁻¹ * y 0, b⁻¹ * y 1], ?_⟩⟩
  · rw [happ u, happ v] at huv; ext i; fin_cases i
    · exact mul_left_cancel₀ h1 (by simpa using congrFun huv 0)
    · exact mul_left_cancel₀ h2 (by simpa using congrFun huv 1)
  · rw [happ]; ext i; fin_cases i
    · simp [← mul_assoc, mul_inv_cancel₀ h1]
    · simp [← mul_assoc, mul_inv_cancel₀ h2]

/-- Explicit crystalline weakly-admissible witness for $\mathbb{Q}_p(1)$ with exact Euler factor
evaluations at $k = 0$ and $j = 2$. -/
theorem tatePhiModule_one_witness (p : ℕ) [hp : Fact p.Prime] :
    ∃ (hp0 : (p : ℚ_[p]) ≠ 0)
      (hbij : Function.Bijective (eulerFactorPos (tateTwist (tatePhiModule p 1) 2 hp0) 0)),
      (tatePhiModule p 1).monodromy = 0 ∧
      (tatePhiModule p 1).IsWeaklyAdmissible (Padic.addValuation (p := p)) ∧
      eulerFactorPos (tatePhiModule p 1) 0 1 = 1 - (p : ℚ_[p])⁻¹ ∧
      perrinRiouEulerOp (tatePhiModule p 1) 2 hp0 hbij 1 =
        (1 - (p : ℚ_[p]) ^ (2 : ℤ)) / (1 - (p : ℚ_[p]) ^ (-3 : ℤ)) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have h1 : eulerFactorPos (tateTwist (tatePhiModule p 1) 2 hp0) 0 =
      (LinearMap.id - ((p : ℚ_[p]) ^ (-3 : ℤ)) • LinearMap.id : ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p]) := by
    ext
    simp only [eulerFactorPos_apply, zpow_zero, tateTwist_frobenius_apply,
      tatePhiModule_frobenius_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul, mul_one, ← zpow_add₀ hp0]
    norm_num
  have hbij : Function.Bijective (eulerFactorPos (tateTwist (tatePhiModule p 1) 2 hp0) 0) := by
    rw [h1]; exact bijective_one_sub_smul_id (sub_ne_zero.mpr (padic_zpow_ne_one p (by omega)).symm)
  refine ⟨hp0, hbij, tatePhiModule_isCrystalline p 1, tatePhiModule_isWeaklyAdmissible p 1,
    by rw [eulerFactorPos_apply, tatePhiModule_frobenius_apply]; simp, ?_⟩
  have heig : (tatePhiModule p 1).frobenius 1 = ((p : ℚ_[p]) ^ (-1 : ℤ)) • (1 : ℚ_[p]) := by
    rw [tatePhiModule_frobenius_apply]; simp
  rw [perrinRiouEulerOp_eigenvector (tatePhiModule p 1) 2 hp0 hbij heig]
  simp only [smul_eq_mul, mul_one, zpow_neg_one, inv_inv]
  rw [show (p : ℚ_[p]) ^ ((2 : ℤ) - 1) * (p : ℚ_[p]) = (p : ℚ_[p]) ^ (2 : ℤ) by
      rw [show (2 : ℤ) - 1 = 1 by norm_num, zpow_one, ← sq, zpow_ofNat],
    show (p : ℚ_[p]) ^ (-2 : ℤ) * (p : ℚ_[p])⁻¹ = (p : ℚ_[p]) ^ (-3 : ℤ) by
      rw [← zpow_neg_one, ← zpow_add₀ hp0]; norm_num]

/-- Explicit crystalline weakly-admissible rank-two witness over $\mathbb{Q}_p$ with eigenvalues
$\alpha = 1$, $\beta = p$, exhibiting exact Perrin-Riou Euler-factor evaluations at $j = 2$
(including the exceptional zero on the $\beta = p$ eigenline) and at $j = -1$. -/
theorem rankTwoUnramifiedPhiModule_padic_witness (p : ℕ) [hp : Fact p.Prime] :
    ∃ (hp0 : (p : ℚ_[p]) ≠ 0)
      (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] (Fin 2 → ℚ_[p]))
      (hbij2 : Function.Bijective (eulerFactorPos (tateTwist M 2 hp0) 0))
      (hbijNeg1 : Function.Bijective (eulerFactorPos (tateTwist M (-1) hp0) 0)),
      M = rankTwoUnramifiedPhiModule p ℚ_[p] 1 (Units.mk0 (p : ℚ_[p]) hp0) ∧
      M.monodromy = 0 ∧
      M.IsWeaklyAdmissible (Padic.addValuation (p := p)) ∧
      perrinRiouEulerOp M 2 hp0 hbij2 ![1, 0] =
        ((1 - (p : ℚ_[p])) / (1 - (p : ℚ_[p]) ^ (-2 : ℤ))) • ![(1 : ℚ_[p]), 0] ∧
      perrinRiouEulerOp M 2 hp0 hbij2 ![0, 1] = 0 ∧
      perrinRiouEulerOp M (-1) hp0 hbijNeg1 ![1, 0] =
        ((1 - (p : ℚ_[p]) ^ (-2 : ℤ)) / (1 - (p : ℚ_[p]))) • ![(1 : ℚ_[p]), 0] ∧
      perrinRiouEulerOp M (-1) hp0 hbijNeg1 ![0, 1] =
        ((1 - (p : ℚ_[p]) ^ (-3 : ℤ)) / (1 - (p : ℚ_[p]) ^ (2 : ℤ))) • ![(0 : ℚ_[p]), 1] := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let β : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) hp0
  let M := rankTwoUnramifiedPhiModule p ℚ_[p] 1 β
  have hαβ : ((1 : ℚ_[p]ˣ) : ℚ_[p]) ≠ (β : ℚ_[p]) := by
    simpa [β] using (padic_zpow_ne_one p (k := 1) one_ne_zero).symm
  have hvp : (Padic.addValuation (p := p)).intVal (p : ℚ_[p]) = 1 :=
    (AddValuation.isUnramifiedPadicValuation_padic p).intVal_natCast
  have hwa : M.IsWeaklyAdmissible (Padic.addValuation (p := p)) :=
    rankTwoUnramifiedPhiModule_isWeaklyAdmissible p ℚ_[p] 1 β (Padic.addValuation (p := p)) hαβ
      (by simp) (by simp [β, hvp]) (by simp [β, hvp])
  have hbij2 : Function.Bijective (eulerFactorPos (tateTwist M 2 hp0) 0) := by
    refine bijective_one_sub_rankTwo 1 β 2 hp0 ?_ ?_
    · rw [Units.val_one, mul_one]; exact sub_ne_zero.mpr (padic_zpow_ne_one p (by omega)).symm
    · change 1 - (p : ℚ_[p]) ^ (-2 : ℤ) * (p : ℚ_[p]) ≠ 0
      rw [show (p : ℚ_[p]) ^ (-2 : ℤ) * (p : ℚ_[p]) = (p : ℚ_[p]) ^ (-1 : ℤ) by
        rw [← zpow_add_one₀ hp0]; norm_num]
      exact sub_ne_zero.mpr (padic_zpow_ne_one p (by omega)).symm
  have hbijNeg1 : Function.Bijective (eulerFactorPos (tateTwist M (-1) hp0) 0) := by
    refine bijective_one_sub_rankTwo 1 β (-1) hp0 ?_ ?_
    · rw [neg_neg, zpow_one, Units.val_one, mul_one]
      exact sub_ne_zero.mpr (by simpa using (padic_zpow_ne_one p (k := 1) one_ne_zero).symm)
    · change 1 - (p : ℚ_[p]) ^ (-(-1 : ℤ)) * (p : ℚ_[p]) ≠ 0
      rw [show (p : ℚ_[p]) ^ (-(-1 : ℤ)) * (p : ℚ_[p]) = (p : ℚ_[p]) ^ (2 : ℤ) by
        rw [neg_neg, zpow_one, ← sq, zpow_ofNat]]
      exact sub_ne_zero.mpr (padic_zpow_ne_one p (by omega)).symm
  have he1 : M.frobenius ![1, 0] = (1 : ℚ_[p]) • ![1, 0] := by
    rw [rankTwoUnramifiedPhiModule_frobenius_apply]; ext i; fin_cases i <;> simp
  have he2 : M.frobenius ![0, 1] = (p : ℚ_[p]) • ![0, 1] := by
    rw [rankTwoUnramifiedPhiModule_frobenius_apply]; ext i; fin_cases i <;> simp [β]
  refine ⟨hp0, M, hbij2, hbijNeg1, rfl, rankTwoUnramifiedPhiModule_isCrystalline p ℚ_[p] 1 β,
    hwa, ?_, ?_, ?_, ?_⟩
  · rw [perrinRiouEulerOp_eigenvector M 2 hp0 hbij2 he1]; simp [show (2 : ℤ) - 1 = 1 by norm_num]
  · rw [perrinRiouEulerOp_eigenvector M 2 hp0 hbij2 he2, show (2 : ℤ) - 1 = 1 by norm_num,
      zpow_one, mul_inv_cancel₀ hp0, sub_self, zero_div, zero_smul]
  · rw [perrinRiouEulerOp_eigenvector M (-1) hp0 hbijNeg1 he1]
    simp [show (-1 : ℤ) - 1 = -2 by norm_num]
  · rw [perrinRiouEulerOp_eigenvector M (-1) hp0 hbijNeg1 he2,
      show (-1 : ℤ) - 1 = -2 by norm_num, neg_neg, zpow_one,
      show (p : ℚ_[p]) ^ (-2 : ℤ) * (p : ℚ_[p])⁻¹ = (p : ℚ_[p]) ^ (-3 : ℤ) by
        rw [← zpow_neg_one, ← zpow_add₀ hp0]; norm_num,
      show (p : ℚ_[p]) * (p : ℚ_[p]) = (p : ℚ_[p]) ^ (2 : ℤ) by rw [← sq, zpow_ofNat]]

end Witnesses

end SyntomicRegulator
