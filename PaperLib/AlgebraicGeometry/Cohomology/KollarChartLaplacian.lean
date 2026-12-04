module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarCoordLaplacian

import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic

/-!
# Principal Symbol and Second-Order Elliptic Form of the Local Twisted Dolbeault Laplacian

Computes the exact principal symbol of `localDolbeaultLaplacian = ∂̄ ∂̄_w^* + ∂̄_w^* ∂̄` on a
complex chart `U_ℂ : Opens (Fin d → ℂ)` with Kähler form `σ` and smooth positive weight `w`:
1. Real-coordinate covector symbols `xiForm10`, `xiForm01`, `delBarSymbol`, `delBarAdjSymbol`.
2. Unitary reduction at `x ∈ chartDom U_ℂ` to the standard flat Kähler metric
   (`laplacianLeadOp_quad_eq`, `laplacianLeadOp_symm_eq`: `T_{jk} + T_{kj} = -((G⁻¹)_{jk}) • id`).
3. Main theorems `localDolbeaultLaplacian_eq_secondOrderDiffOp` and
   `localDolbeaultLaplacian_add_id_eq_secondOrderDiffOp`, expressing `Δ_{∂̄, w}` and
   `Δ_{∂̄, w} + id` as strictly elliptic `secondOrderDiffOp` operators with principal matrix
   `laplacianPrincipal hσ x j k = (1 / 2) * (G(x)⁻¹)_{jk}`.
-/

@[expose] public section

noncomputable section

open Bundle MeasureTheory Set TopologicalSpace Topology TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold ComplexConjugate Matrix
open scoped RealInnerProductSpace ComplexOrder

namespace AlgebraicGeometry.Kollar

local instance instFiniteDimensionalRealFinComplexCL2 (d : ℕ) :
    FiniteDimensional ℝ (Fin d → ℂ) :=
  FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

/-! ### 1. Principal symbol via pointwise adjointness and unitary reduction -/

section PrincipalSymbol

variable {d : ℕ} {U_ℂ : Opens (Fin d → ℂ)} {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) U_ℂ}

/-- The `(1, 0)` covector `ξ^{1,0} = ∑_a (1/2)(ξ_{2a} - i ξ_{2a+1}) dz_a`. -/
def xiForm10 (d : ℕ) (ξ : CoordinateSpace (2 * d)) : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  ∑ a : Fin d,
    ((1 / 2 : ℂ) * ((ξ ⟨2 * a.1, by omega⟩ : ℂ) - Complex.I * (ξ ⟨2 * a.1 + 1, by omega⟩ : ℂ))) •
      dzForm d a

/-- The `(0, 1)` covector `ξ^{0,1} = ∑_a (1/2)(ξ_{2a} + i ξ_{2a+1}) d z̄_a`. -/
def xiForm01 (d : ℕ) (ξ : CoordinateSpace (2 * d)) : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  ∑ a : Fin d,
    ((1 / 2 : ℂ) * ((ξ ⟨2 * a.1, by omega⟩ : ℂ) + Complex.I * (ξ ⟨2 * a.1 + 1, by omega⟩ : ℂ))) •
      dzBarForm d a

/-- `xiForm10` and `xiForm01` sum to the real covector `v ↦ ⟪(coordToComplex d).symm v, ξ⟫`. -/
theorem xiForm10_add_xiForm01_apply (d : ℕ) (ξ : CoordinateSpace (2 * d)) (v : Fin d → ℂ) :
    xiForm10 d ξ ![v] + xiForm01 d ξ ![v] = ((⟪(coordToComplex d).symm v, ξ⟫ : ℝ) : ℂ) := by
  simp only [xiForm10, xiForm01, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, dzForm_apply, dzBarForm_apply, Matrix.cons_val_zero,
    smul_eq_mul, ← Finset.sum_add_distrib]
  rw [PiLp.inner_apply, sum_fin_two_mul, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : (coordToComplex d).symm v ⟨2 * a.1, by omega⟩ = (v a).re := by
    rw [coordToComplex_symm_apply]; simp
  have h2 : (coordToComplex d).symm v ⟨2 * a.1 + 1, by omega⟩ = (v a).im := by
    rw [coordToComplex_symm_apply]
    have hdiv : (⟨(2 * a.1 + 1) / 2, by omega⟩ : Fin d) = a := Fin.ext (by dsimp; omega)
    simp [hdiv]
  simp only [RCLike.inner_apply, conj_trivial, h1, h2, Complex.ofReal_add, Complex.ofReal_mul]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- Complex conjugation maps `xiForm01 d ξ` to `xiForm10 d ξ`. -/
@[simp] theorem conj_xiForm01_apply (d : ℕ) (ξ : CoordinateSpace (2 * d))
    (v : Fin 1 → Fin d → ℂ) : conj (xiForm01 d ξ v) = xiForm10 d ξ v := by
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv]
  simp only [xiForm01, xiForm10, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, dzForm_apply, dzBarForm_apply, Matrix.cons_val_zero,
    smul_eq_mul, map_sum, map_mul, map_add, map_div₀, map_one, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, Complex.conj_conj, neg_mul, ← sub_eq_add_neg]

/-- `xiForm10 d ξ` has type `(1, 0)`. -/
theorem xiForm10_isOfType (d : ℕ) (ξ : CoordinateSpace (2 * d)) :
    (xiForm10 d ξ).IsOfType (complexJ0 d) 1 0 :=
  Submodule.sum_mem (typeFormSubmodule d 1 0) fun a _ ↦ Submodule.smul_mem _ _ (dzForm_isOfType a)

/-- `xiForm01 d ξ` has type `(0, 1)`. -/
theorem xiForm01_isOfType (d : ℕ) (ξ : CoordinateSpace (2 * d)) :
    (xiForm01 d ξ).IsOfType (complexJ0 d) 0 1 :=
  Submodule.sum_mem (typeFormSubmodule d 0 1) fun a _ ↦
    Submodule.smul_mem _ _ (dzBarForm_isOfType a)

/-- `∑_r ξ_r • delDirAlt d k r α = wedgeOne (xiForm10 d ξ) α`. -/
theorem sum_delDirAlt_eq_wedgeOne (d k : ℕ) (ξ : CoordinateSpace (2 * d))
    (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    ∑ r : Fin (2 * d), (ξ r : ℂ) • delDirAlt d k r α = wedgeOne (xiForm10 d ξ) α := by
  rw [sum_fin_two_mul, xiForm10, wedgeOne_sum_left]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [delDirAlt_even, delDirAlt_odd, wedgeOne_smul_left, ← extDz_apply]
  ext v; simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]; ring

/-- `∑_r ξ_r • delBarDirAlt d k r α = wedgeOne (xiForm01 d ξ) α`. -/
theorem sum_delBarDirAlt_eq_wedgeOne (d k : ℕ) (ξ : CoordinateSpace (2 * d))
    (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    ∑ r : Fin (2 * d), (ξ r : ℂ) • delBarDirAlt d k r α = wedgeOne (xiForm01 d ξ) α := by
  rw [sum_fin_two_mul, xiForm01, wedgeOne_sum_left]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [delBarDirAlt_even, delBarDirAlt_odd, wedgeOne_smul_left, ← extDzBar_apply]
  ext v; simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]; ring

/-- Principal symbol of `∂̄` on `TypeFormFiber d p q`. -/
def delBarSymbol (d p q : ℕ) (ξ : CoordinateSpace (2 * d)) :
    TypeFormFiber d p q →L[ℂ] TypeFormFiber d p (q + 1) :=
  ∑ r : Fin (2 * d), (ξ r : ℂ) • delBarTypeDirOp d p q r

/-- Principal symbol of `localDelBarAdj` at `x ∈ chartDom U_ℂ`. -/
def delBarAdjSymbol (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ) (x ξ : CoordinateSpace (2 * d)) :
    TypeFormFiber d p (q + 1) →L[ℂ] TypeFormFiber d p q :=
  ∑ r : Fin (2 * d), (ξ r : ℂ) • localDelBarAdjDirOp hσ p q x r

private lemma wedgeOne_dzBar_isOfType {d p q : ℕ} (a : Fin d)
    {α : (Fin d → ℂ) [⋀^Fin (p + q)]→L[ℝ] ℂ} (hα : α.IsOfType (complexJ0 d) p q) :
    (wedgeOne (dzBarForm d a) α).IsOfType (complexJ0 d) p (q + 1) := by
  refine ContinuousAlternatingMap.isOfType_iff.mpr ⟨by omega, ?_⟩
  ext v
  simp only [ContinuousLinearMap.alternatingDerivation_apply, wedgeOne_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  have hterm (i : Fin (p + q + 1)) :
      ∑ j : Fin (p + q + 1), (-1 : ℂ) ^ (i : ℕ) *
        dzBarForm d a ![Function.update v j (complexJ0 d (v j)) i] *
        α (i.removeNth (Function.update v j (complexJ0 d (v j)))) =
      (-1 : ℂ) ^ (i : ℕ) * (-Complex.I * dzBarForm d a ![v i]) * α (i.removeNth v) +
      (-1 : ℂ) ^ (i : ℕ) * dzBarForm d a ![v i] *
        ((complexJ0 d).alternatingDerivation α (i.removeNth v)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · have hrm : i.removeNth (Function.update v i (complexJ0 d (v i))) = i.removeNth v := by
        funext m; simp [Fin.removeNth, Fin.succAbove_ne]
      rw [Function.update_self, hrm, dzBarForm_apply, dzBarForm_apply]
      simp only [Matrix.cons_val_zero]
      change (-1 : ℂ) ^ (i : ℕ) * conj (Complex.I * v i a) * α (i.removeNth v) = _
      rw [map_mul, Complex.conj_I]
    · rw [ContinuousLinearMap.alternatingDerivation_apply, Finset.mul_sum]; symm
      refine Finset.sum_nbij (fun m ↦ i.succAbove m)
        (fun m _ ↦ Finset.mem_erase.mpr ⟨i.succAbove_ne m, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ i.succAbove_right_injective h)
        (fun j hj ↦ by
          obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj)
          exact ⟨m, Finset.mem_univ m, hm⟩) (fun m _ ↦ ?_)
      rw [Function.update_of_ne (i.succAbove_ne m).symm]
      have hrm : i.removeNth (Function.update v (i.succAbove m)
            (complexJ0 d (v (i.succAbove m)))) =
          Function.update (i.removeNth v) m (complexJ0 d (i.removeNth v m)) := by
        funext r; simp only [Fin.removeNth, Function.update]; by_cases h1 : r = m
        · subst h1; simp
        · simp [h1, show i.succAbove r ≠ i.succAbove m from
            fun h ↦ h1 (i.succAbove_right_injective h)]
      rw [hrm]
  simp_rw [hterm, hα.alternatingDerivation_eq, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring

/-- Action of `delBarSymbol` via `wedgeOne (xiForm01 d ξ)`. -/
theorem typeFormIncl_delBarSymbol (d p q : ℕ) (ξ : CoordinateSpace (2 * d))
    (u : TypeFormFiber d p q) :
    typeFormIncl d p (q + 1) (delBarSymbol d p q ξ u) =
      wedgeOne (xiForm01 d ξ) (typeFormIncl d p q u) := by
  have h1 : delBarSymbol d p q ξ u =
      typeFormProj d p (q + 1) (wedgeOne (xiForm01 d ξ) (typeFormIncl d p q u)) := by
    rw [← sum_delBarDirAlt_eq_wedgeOne, map_sum]
    simp only [delBarSymbol, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      delBarTypeDirOp_apply, typeFormProj_smul]; rfl
  rw [h1]; refine typeFormIncl_typeFormProj ?_; rw [xiForm01, wedgeOne_sum_left]
  refine Submodule.sum_mem (typeFormSubmodule d p (q + 1)) fun a _ ↦ ?_
  rw [wedgeOne_smul_left]
  exact Submodule.smul_mem _ _ (wedgeOne_dzBar_isOfType a (typeFormIncl_isOfType d p q u))

private lemma pairedWedge_one_apply_eq_wedgeOne' {k : ℕ}
    (η : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (β : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
    (v : Fin (k + 1) → Fin d → ℂ) :
    ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η β
        (v ∘ Fin.cast (Nat.add_comm 1 k)) = wedgeOne η β v := by
  induction k with
  | zero =>
    have hv : v = ![v 0] := funext fun a ↦ by fin_cases a; rfl
    have hc : v ∘ Fin.cast (Nat.add_comm 1 0) = ![v 0] := funext fun a ↦ by fin_cases a; rfl
    rw [hc, ContinuousAlternatingMap.pairedWedge_apply_zero_right, mulℂ_apply, hv, wedgeOne_apply,
      Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero]
    exact congrArg (η ![v 0] * β ·) (Subsingleton.elim _ _)
  | succ m ih =>
    have hv : v = Matrix.vecCons (v 0) (Fin.tail v) := (Matrix.cons_head_tail v).symm
    let w : Fin (0 + 1 + m) → Fin d → ℂ := Fin.tail v ∘ Fin.cast (show 0 + 1 + m = m + 1 by omega)
    have harg : v ∘ Fin.cast (Nat.add_comm 1 (m + 1)) = Matrix.vecCons (v 0) w :=
      funext fun a ↦ Fin.cases rfl (fun _ ↦ congrArg v (Fin.ext rfl)) a
    have hcur := ContinuousAlternatingMap.curryLeftTopological_pairedWedge (k := 0) (l := m)
      mulℂ mulℂ.continuous₂ η β (v 0) w
    rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply] at hcur
    have hfirst : ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
          (η.curryLeftTopological (v 0)) β
          (w ∘ Fin.cast (show 0 + (m + 1) = 0 + 1 + m by omega)) = η ![v 0] * β (Fin.tail v) := by
      rw [ContinuousAlternatingMap.pairedWedge_apply]
      have h0 : (η.curryLeftTopological (v 0)) 0 = η ![v 0] := by
        rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply]
        congr 1; ext a; fin_cases a; rfl
      have hperm (τ : Equiv.Perm (Fin (0 + (m + 1)))) :
          Equiv.Perm.sign τ • mulℂ
              (η.curryLeftTopological (v 0) fun i ↦
                (w ∘ Fin.cast (show 0 + (m + 1) = 0 + 1 + m by omega)) (τ (Fin.castAdd _ i)))
              (β fun j ↦
                (w ∘ Fin.cast (show 0 + (m + 1) = 0 + 1 + m by omega)) (τ (Fin.natAdd 0 j))) =
          η ![v 0] * β (Fin.tail v) := by
        have hi0 : (fun i : Fin 0 ↦ (w ∘ Fin.cast (show 0 + (m + 1) = 0 + 1 + m by omega))
            (τ (Fin.castAdd (m + 1) i))) = 0 := Subsingleton.elim _ _
        have hβarg : (fun j : Fin (m + 1) ↦ (w ∘ Fin.cast (show 0 + (m + 1) = 0 + 1 + m by omega))
            (τ (Fin.natAdd 0 j))) = Fin.tail v ∘ ((finCongr (Nat.zero_add (m + 1))).permCongr τ) :=
          funext fun j ↦ by
            simp only [Function.comp_apply, w, Equiv.permCongr_apply, finCongr_symm_apply,
              finCongr_apply]; exact congrArg v (Fin.ext (by simp))
        rw [hi0, h0, hβarg, mulℂ_apply]
        have hp := β.toAlternatingMap.map_perm (Fin.tail v)
          ((finCongr (Nat.zero_add (m + 1))).permCongr τ)
        change Equiv.Perm.sign τ • (η ![v 0] * β.toAlternatingMap _) = _
        rw [hp, Equiv.Perm.sign_permCongr, Units.smul_def, Units.smul_def, zsmul_eq_mul,
          zsmul_eq_mul]
        have hsq : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
        linear_combination (η ![v 0] * β (Fin.tail v)) * hsq
      simp only [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, Nat.factorial_zero, Nat.cast_one, one_mul, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_natCast]
      rw [show (0 + (m + 1)).factorial = (m + 1).factorial by simp, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))), one_mul]
    have hsec : ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η
          (β.curryLeftTopological (v 0)) w = wedgeOne η (β.curryLeft (v 0)) (Fin.tail v) := by
      have hcur_eq : β.curryLeftTopological (v 0) = β.curryLeft (v 0) :=
        ContinuousAlternatingMap.ext fun _ ↦ by
          rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply,
            ContinuousAlternatingMap.curryLeft_apply_apply]
      rw [hcur_eq]; exact ih (β.curryLeft (v 0)) (Fin.tail v)
    have hwc := congrArg (fun A : (Fin d → ℂ) [⋀^Fin (m + 1)]→L[ℝ] ℂ ↦ A (Fin.tail v))
      (curryLeft_wedgeOne η β (v 0))
    rw [ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← hv] at hwc
    rw [harg, hcur, hfirst, hsec, pow_one, neg_one_smul, ← sub_eq_add_neg, hwc]

private lemma pairedWedge_cast_apply {k₁ k₂ l₁ l₂ n : ℕ} (hk : k₁ = k₂) (hl : l₁ = l₂)
    (h1 : k₁ + l₁ = n) (h2 : k₂ + l₂ = n)
    (α : (Fin d → ℂ) [⋀^Fin k₁]→L[ℝ] ℂ) (β : (Fin d → ℂ) [⋀^Fin l₁]→L[ℝ] ℂ)
    (α' : (Fin d → ℂ) [⋀^Fin k₂]→L[ℝ] ℂ) (β' : (Fin d → ℂ) [⋀^Fin l₂]→L[ℝ] ℂ)
    (hα : ∀ v, α v = α' (v ∘ Fin.cast hk.symm))
    (hβ : ∀ v, β v = β' (v ∘ Fin.cast hl.symm))
    (v : Fin n → Fin d → ℂ) :
    ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ α β (v ∘ Fin.cast h1) =
      ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ α' β' (v ∘ Fin.cast h2) := by
  subst hk; subst hl
  have hαe : α = α' := by ext u; exact hα u
  have hβe : β = β' := by ext u; exact hβ u
  subst hαe; subst hβe; rfl

private lemma kahlerPointwiseInner_neg_star_wedge_star (hσ : σ.IsKahler (Fin d → ℂ)) {k l : ℕ}
    (hkl : (k + 1) + l = 2 * d) {x : CoordinateSpace (2 * d)} (hx : x ∈ chartDom U_ℂ)
    (ξ : CoordinateSpace (2 * d)) (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
    (β : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    let y : U_ℂ := ⟨coordToComplex d x, hx⟩
    let γ : (Fin d → ℂ) [⋀^Fin (l + 1)]→L[ℝ] ℂ :=
      wedgeOne (xiForm10 d ξ) ((complexHodgeStar hσ hkl (constSmoothForm U_ℂ β)).1 y)
    kahlerPointwiseInner hσ (constSmoothForm U_ℂ α)
        (-complexHodgeStar hσ (show (l + 1) + k = 2 * d by omega) (constSmoothForm U_ℂ γ)) y =
      -kahlerPointwiseInner hσ (constSmoothForm U_ℂ (wedgeOne (xiForm01 d ξ) α))
        (constSmoothForm U_ℂ β) y := by
  intro y γ
  have hlk : (l + 1) + k = 2 * d := by omega
  have hkl' : k + (l + 1) = 2 * d := by omega
  have h1lk : k + (1 + l) = 2 * d := by omega
  have h1kl : (1 + k) + l = 2 * d := by omega
  let αF : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ k := constSmoothForm U_ℂ α
  let βF : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ (k + 1) := constSmoothForm U_ℂ β
  let bT : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) y := stdRealBasis d
  have hvol_ne : ((kahlerVolumeForm hσ).1 y bT : ℂ) ≠ 0 := by
    have hpos : 0 < formCoordFun (kahlerVolumeForm hσ) x (stdRealBasis d) :=
      kahlerVolDensity_pos hσ hx
    rw [formCoordFun_of_mem _ hx] at hpos; exact Complex.ofReal_ne_zero.mpr hpos.ne'
  refine mul_right_cancel₀ hvol_ne ?_
  have hwL := wedgeC_conjForm_complexHodgeStar hσ hkl' αF
    (-complexHodgeStar hσ hlk (constSmoothForm U_ℂ γ)) y (bT ∘ finCongr hkl')
  have hwR := wedgeC_conjForm_complexHodgeStar hσ hkl
    (constSmoothForm U_ℂ (wedgeOne (xiForm01 d ξ) α)) βF y (bT ∘ finCongr hkl)
  rw [show (bT ∘ finCongr hkl') ∘ finCongr hkl'.symm = bT from by funext r; simp] at hwL
  rw [show (bT ∘ finCongr hkl) ∘ finCongr hkl.symm = bT from by funext r; simp] at hwR
  rw [← hwL, neg_mul, ← hwR]
  let αc : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ := (conjForm αF).1 y
  let βs : (Fin d → ℂ) [⋀^Fin l]→L[ℝ] ℂ := (complexHodgeStar hσ hkl βF).1 y
  have hstL : ((complexHodgeStar hσ hkl' (-complexHodgeStar hσ hlk (constSmoothForm U_ℂ γ))).1 y :
      (Fin d → ℂ) [⋀^Fin (l + 1)]→L[ℝ] ℂ) = (-((-1 : ℂ) ^ (l + 1))) • γ := by
    rw [map_neg, complexHodgeStar_complexHodgeStar hσ hlk hkl' (constSmoothForm U_ℂ γ)]
    refine ContinuousAlternatingMap.ext fun w ↦ ?_
    have hγ : ((constSmoothForm U_ℂ γ).1 y : (Fin d → ℂ) [⋀^Fin (l + 1)]→L[ℝ] ℂ) = γ :=
      constSmoothForm_apply U_ℂ γ y
    change -((-1 : ℂ) ^ (l + 1) * ((constSmoothForm U_ℂ γ).1 y :
      (Fin d → ℂ) [⋀^Fin (l + 1)]→L[ℝ] ℂ) w) = (-((-1 : ℂ) ^ (l + 1))) * γ w
    rw [hγ]; ring_nf; rfl
  have hLHS : (SmoothForm.wedgeWith mulℂ (conjForm αF)
        (complexHodgeStar hσ hkl' (-complexHodgeStar hσ hlk (constSmoothForm U_ℂ γ)))).1 y
        (bT ∘ finCongr hkl') =
      -((-1 : ℂ) ^ (l + 1)) * ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ αc
        (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ (xiForm10 d ξ) βs)
        (bT ∘ Fin.cast h1lk) := by
    rw [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply']
    change ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ αc
        ((complexHodgeStar hσ hkl' (-complexHodgeStar hσ hlk (constSmoothForm U_ℂ γ))).1 y :
          (Fin d → ℂ) [⋀^Fin (l + 1)]→L[ℝ] ℂ) (bT ∘ Fin.cast hkl') = _
    rw [hstL]
    have hsm : ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ αc
          ((-((-1 : ℂ) ^ (l + 1))) • γ) =
        (-((-1 : ℂ) ^ (l + 1))) •
          ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ αc γ :=
      ContinuousAlternatingMap.pairedWedge_smul_right_of_map_smul mulℂ mulℂ.continuous₂
        (fun a b ↦ by simp [mulℂ_apply]; ring) αc γ
    rw [hsm, ContinuousAlternatingMap.smul_apply, smul_eq_mul]; congr 1
    exact pairedWedge_cast_apply rfl (Nat.add_comm l 1) hkl' h1lk αc γ αc
      (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ (xiForm10 d ξ) βs)
      (fun _ ↦ rfl) (fun w ↦ (pairedWedge_one_apply_eq_wedgeOne' (xiForm10 d ξ) βs w).symm) bT
  have hRHS_eq : (SmoothForm.wedgeWith mulℂ
        (conjForm (constSmoothForm U_ℂ (wedgeOne (xiForm01 d ξ) α)))
        (complexHodgeStar hσ hkl βF)).1 y (bT ∘ finCongr hkl) =
      ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
        (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ (xiForm10 d ξ) αc) βs
        (bT ∘ Fin.cast h1kl) := by
    rw [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply']
    have hconj_eq (w : Fin (k + 1) → Fin d → ℂ) :
        (conjForm (constSmoothForm U_ℂ (wedgeOne (xiForm01 d ξ) α))).1 y w =
          ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ (xiForm10 d ξ) αc
            (w ∘ Fin.cast (Nat.add_comm k 1).symm) := by
      have hcw : ((conjForm (constSmoothForm U_ℂ (wedgeOne (xiForm01 d ξ) α))).1 y :
          (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) w = wedgeOne (xiForm10 d ξ) αc w := by
        have hv := conjForm_apply (constSmoothForm U_ℂ (wedgeOne (xiForm01 d ξ) α)) y w
        have hc0 : ((constSmoothForm U_ℂ (wedgeOne (xiForm01 d ξ) α)).1 y :
            (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) = wedgeOne (xiForm01 d ξ) α :=
          constSmoothForm_apply U_ℂ _ y
        have hvv : ((conjForm (constSmoothForm U_ℂ (wedgeOne (xiForm01 d ξ) α))).1 y :
            (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) w = conj (wedgeOne (xiForm01 d ξ) α w) := by
          change _ = conj (((constSmoothForm U_ℂ (wedgeOne (xiForm01 d ξ) α)).1 y :
            (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) w) at hv
          rw [hc0] at hv; exact hv
        rw [hvv, wedgeOne_apply, wedgeOne_apply, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, map_mul, map_pow, map_neg, map_one, conj_xiForm01_apply]
        have ha := conjForm_apply αF y (i.removeNth w)
        have hα0 : (αF.1 y : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) = α := constSmoothForm_apply U_ℂ α y
        change αc (i.removeNth w) = conj ((αF.1 y : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (i.removeNth w))
          at ha
        rw [hα0] at ha; rw [ha]; rfl
      exact hcw.trans (pairedWedge_one_apply_eq_wedgeOne' (xiForm10 d ξ) αc w).symm
    exact pairedWedge_cast_apply (Nat.add_comm k 1) rfl hkl h1kl
      ((conjForm (constSmoothForm U_ℂ (wedgeOne (xiForm01 d ξ) α))).1 y) βs
      (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ (xiForm10 d ξ) αc) βs
      hconj_eq (fun _ ↦ rfl) bT
  have h1_assoc : ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
        (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ αc (xiForm10 d ξ)) βs
        (bT ∘ Fin.cast hkl) =
      ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ αc
        (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ (xiForm10 d ξ) βs)
        (bT ∘ Fin.cast h1lk) :=
    (ContinuousAlternatingMap.pairedWedge_assoc mulℂ mulℂ mulℂ mulℂ
      mulℂ.continuous₂ mulℂ.continuous₂ mulℂ.continuous₂ mulℂ.continuous₂
      (fun a b c ↦ by simp [mulℂ_apply, mul_assoc]) αc (xiForm10 d ξ) βs
      (bT ∘ Fin.cast hkl)).trans (congrArg _ (funext fun i ↦ congrArg bT (Fin.ext rfl)))
  have hcomm_eq : ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
        (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ (xiForm10 d ξ) αc) βs
        (bT ∘ Fin.cast h1kl) =
      (-1 : ℂ) ^ k * ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
        (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ αc (xiForm10 d ξ)) βs
        (bT ∘ Fin.cast hkl) := by
    have hsm : ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
          (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ (xiForm10 d ξ) αc) βs
          (bT ∘ Fin.cast h1kl) =
        ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
          ((-1 : ℝ) ^ k •
            ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ αc (xiForm10 d ξ)) βs
          (bT ∘ Fin.cast hkl) :=
      pairedWedge_cast_apply (Nat.add_comm 1 k) rfl h1kl hkl
        (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ (xiForm10 d ξ) αc) βs
        ((-1 : ℝ) ^ k •
          ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ αc (xiForm10 d ξ)) βs
        (fun w ↦ by
          have h := ContinuousAlternatingMap.pairedWedge_comm mulℂ.continuous₂
            (fun a b ↦ by simp [mulℂ_apply, mul_comm]) (xiForm10 d ξ) αc w
          rw [one_mul] at h; exact h.trans (ContinuousAlternatingMap.smul_apply _ _ _).symm)
        (fun _ ↦ rfl) bT
    rw [hsm, ContinuousAlternatingMap.pairedWedge_smul_left, ContinuousAlternatingMap.smul_apply,
      Complex.real_smul]; push_cast; rfl
  have hpar : (-1 : ℂ) ^ (l + 1) = (-1 : ℂ) ^ k := by
    have h1 : (-1 : ℂ) ^ (l + 1) * (-1 : ℂ) ^ k = 1 := by
      rw [← pow_add, show (l + 1) + k = 2 * d by omega, pow_mul, neg_one_sq, one_pow]
    have h2 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination (-1 : ℂ) ^ k * h1 - (-1 : ℂ) ^ (l + 1) * h2
  rw [hLHS, hRHS_eq, hcomm_eq, ← h1_assoc, hpar, neg_mul]

private lemma kahler_inner_eq_sigma (hσ : σ.IsKahler (Fin d → ℂ)) (y : U_ℂ)
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ)
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric y)) :
    inner ℝ u v = (σ.1 y ![u, fun a ↦ Complex.I * (v : Fin d → ℂ) a] : ℝ) := by
  let yg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric y
  rw [WithMetric.inner_def, hσ.toContMDiffRiemannianMetric_inner, SmoothBundleForm.eval₂_apply]
  have hm (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) yg) :
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (WithMetric.ofWithMetric : WithMetric hσ.toContMDiffRiemannianMetric → U_ℂ) yg w :
        Fin d → ℂ) = w :=
    congrArg (fun L : TangentSpace 𝓘(ℝ, Fin d → ℂ) yg →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) y ↦
        (L w : Fin d → ℂ)) (WithMetric.mfderiv_ofWithMetric yg)
  rw [hm, hm]
  let u' : TangentSpace 𝓘(ℝ, Fin d → ℂ) y := (u : Fin d → ℂ)
  let v' : TangentSpace 𝓘(ℝ, Fin d → ℂ) y := (v : Fin d → ℂ)
  have hJ : (ofComplexManifold (Fin d → ℂ) U_ℂ).toEndomorphism y v' =
      ((fun a ↦ Complex.I * (v : Fin d → ℂ) a : Fin d → ℂ) : TangentSpace 𝓘(ℝ, Fin d → ℂ) y) := by
    rw [toEndomorphism_ofComplexManifold]; rfl
  change (σ.1 y ![u', (ofComplexManifold (Fin d → ℂ) U_ℂ).toEndomorphism y v'] : ℝ) = _
  rw [hJ]

private lemma complex_I_smul_stdRealVec {d : ℕ} (a : Fin d) :
    Complex.I • stdRealVec d a = stdImagVec d a := by
  have hval (c : Fin d) : stdRealVec d a c = if c = a then 1 else 0 := by
    rw [← stdRealBasisVec_even_eq, ← coordToComplex_coordBasis, coordToComplex_apply,
      coordBasis_apply, coordBasis_apply]
    have h1 : (⟨2 * c.1, by omega⟩ : Fin (2 * d)) = ⟨2 * a.1, by omega⟩ ↔ c = a := by
      constructor <;> intro h
      · exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · subst h; rfl
    have h2 : (⟨2 * c.1 + 1, by omega⟩ : Fin (2 * d)) ≠ ⟨2 * a.1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [h1, h2, ↓reduceIte]; split_ifs <;> apply Complex.ext <;> simp
  apply (coordToComplex d).symm.injective
  rw [coordToComplex_symm_stdImagVec]; ext r
  rw [coordToComplex_symm_apply, coordBasis_apply]
  simp only [Pi.smul_apply, smul_eq_mul, hval]
  by_cases hmod : r.1 % 2 = 0
  · have hne : r ≠ ⟨2 * a.1 + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [hmod, hne, ↓reduceIte]; split_ifs <;> simp
  · have hm : r.1 % 2 = 1 := by omega
    have hiff : (⟨r.1 / 2, by omega⟩ : Fin d) = a ↔ r = ⟨2 * a.1 + 1, by omega⟩ := by
      constructor <;> intro h
      · exact Fin.ext (by have : r.1 / 2 = a.1 := congrArg Fin.val h; dsimp; omega)
      · exact Fin.ext (by have : r.1 = 2 * a.1 + 1 := congrArg Fin.val h; dsimp; omega)
    by_cases hca : (⟨r.1 / 2, by omega⟩ : Fin d) = a
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod),
        ite_eq_left_iff.mpr (fun h ↦ absurd hca h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mp hca) h)]; simp
    · simp [hmod, hca, mt hiff.mpr hca]

private lemma coord_eq_sum_coordBasis {n : ℕ} (v : CoordinateSpace n) :
    v = ∑ k : Fin n, v k • coordBasis k := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' v]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply]

private lemma coord_matrix_apply {d : ℕ} (T : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
    (v : CoordinateSpace (2 * d)) (j : Fin (2 * d)) :
    (coordToComplex d).symm (T (coordToComplex d v)) j =
      Matrix.mulVec (fun r k ↦ (coordToComplex d).symm (T (stdRealBasisVec d k)) r)
        (fun k ↦ v k) j := by
  conv_lhs => rw [coord_eq_sum_coordBasis v, map_sum, map_sum, map_sum]
  simp only [map_smul, coordToComplex_coordBasis, Matrix.mulVec, dotProduct]
  have hsm (k : Fin (2 * d)) :
      (coordToComplex d).symm (T (v k • stdRealBasisVec d k)) =
        v k • (coordToComplex d).symm (T (stdRealBasisVec d k)) := by
    rw [T.map_smul_of_tower (v k), map_smul]
  simp_rw [hsm]
  change EuclideanSpace.proj j (∑ k : Fin (2 * d),
      v k • (coordToComplex d).symm (T (stdRealBasisVec d k))) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul]; change v k * _ = _ * v k; exact mul_comm _ _

private lemma exists_unitary_frame_at (hσ : σ.IsKahler (Fin d → ℂ))
    {x : CoordinateSpace (2 * d)} (hx : x ∈ chartDom U_ℂ) :
    ∃ (M : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)),
      (let R : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
          fun j k ↦ (coordToComplex d).symm (M (stdRealBasisVec d k)) j;
        R * Rᵀ = kahlerInvMetricMat hσ x) ∧
      (∀ k : ℕ, ∀ φ ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ k,
        kahlerPointwiseInner hσ φ ψ ⟨coordToComplex d x, hx⟩ =
        hermFormInner
          ((φ.1 ⟨coordToComplex d x, hx⟩ : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ).compContinuousLinearMap
            (M.toContinuousLinearMap.restrictScalars ℝ))
          ((ψ.1 ⟨coordToComplex d x, hx⟩ : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ).compContinuousLinearMap
            (M.toContinuousLinearMap.restrictScalars ℝ))) := by
  let y : U_ℂ := ⟨coordToComplex d x, hx⟩
  let yg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric y
  let toT : (Fin d → ℂ) → TangentSpace 𝓘(ℝ, Fin d → ℂ) yg := fun u ↦ u
  let g (u v : Fin d → ℂ) : ℝ := σ.1 y ![u, fun a ↦ Complex.I * v a]
  have hg_inner (u v : Fin d → ℂ) : inner ℝ (toT u) (toT v) = g u v :=
    kahler_inner_eq_sigma hσ y (toT u) (toT v)
  have hg_symm (u v : Fin d → ℂ) : g v u = g u v := by rw [← hg_inner, ← hg_inner, real_inner_comm]
  have hσ_neg (u v : Fin d → ℂ) : σ.1 y ![u, -v] = -σ.1 y ![u, v] := by
    let m : Fin 2 → TangentSpace 𝓘(ℝ, Fin d → ℂ) y := ![u, v]
    have h := (σ.1 y).map_update_neg m 1 v
    change (σ.1 y).toAlternatingMap (Function.update m 1 (-v)) =
      -(σ.1 y).toAlternatingMap (Function.update m 1 v) at h
    rw [show Function.update m 1 (-v) = (![u, -v] : Fin 2 → TangentSpace 𝓘(ℝ, Fin d → ℂ) y) from
        by ext i; fin_cases i <;> rfl,
      show Function.update m 1 v = m from by ext i; fin_cases i <;> rfl] at h; exact h
  have hg_sigma (u v : Fin d → ℂ) : σ.1 y ![u, v] = -g u (Complex.I • v) := by
    change σ.1 y ![u, v] = -σ.1 y ![u, fun a ↦ Complex.I * ((Complex.I • v) a)]
    rw [show (fun a ↦ Complex.I * ((Complex.I • v) a)) = -v from by ext a; simp [← mul_assoc],
      hσ_neg, _root_.neg_neg]
  have hg_I (u v : Fin d → ℂ) : g (Complex.I • u) (Complex.I • v) = g u v := by
    have h3 : σ.1 y ![v, Complex.I • u] = -σ.1 y ![Complex.I • u, v] := by
      have h := (σ.1 y).map_swap (![Complex.I • u, v] : Fin 2 → TangentSpace 𝓘(ℝ, Fin d → ℂ) y)
        (by decide : (0 : Fin 2) ≠ 1)
      rw [show (![Complex.I • u, v] : Fin 2 → TangentSpace 𝓘(ℝ, Fin d → ℂ) y) ∘
        Equiv.swap (0 : Fin 2) 1 = ![v, Complex.I • u] from by ext i; fin_cases i <;> rfl] at h
      exact h
    change σ.1 y ![Complex.I • u, fun a ↦ Complex.I * ((Complex.I • v) a)] = _
    rw [show (fun a ↦ Complex.I * ((Complex.I • v) a)) = -v from by ext a; simp [← mul_assoc],
      hσ_neg, ← h3, show Complex.I • u = fun a ↦ Complex.I * u a from rfl]; exact hg_symm u v
  have hg_I_skew (u v : Fin d → ℂ) : g u (Complex.I • v) = -g (Complex.I • u) v := by
    have h := hg_I u (Complex.I • v); rw [smul_smul, Complex.I_mul_I, neg_one_smul] at h
    rw [← h, show g (Complex.I • u) (-v) = -g (Complex.I • u) v from by
      rw [← hg_inner, ← hg_inner]; exact inner_neg_right (toT (Complex.I • u)) (toT v)]
  let h₀ : Matrix (Fin d) (Fin d) ℂ := fun a b ↦
    (g (stdRealVec d a) (stdRealVec d b) : ℂ) -
      Complex.I * (g (stdRealVec d a) (stdImagVec d b) : ℂ)
  have h0_herm : h₀.IsHermitian := by
    ext a b; rw [Matrix.conjTranspose_apply]
    have hsk : g (stdRealVec d b) (stdImagVec d a) = -g (stdRealVec d a) (stdImagVec d b) := by
      rw [← complex_I_smul_stdRealVec a, ← complex_I_smul_stdRealVec b, hg_I_skew, hg_symm]
    simp only [h₀, RCLike.star_def, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [hg_symm (stdRealVec d a) (stdRealVec d b), hsk]; push_cast; ring
  have hg_eq_h0 (u v : Fin d → ℂ) :
      (g u v : ℂ) - Complex.I * (g u (Complex.I • v) : ℂ) =
        ∑ a : Fin d, ∑ b : Fin d, h₀ a b * (conj (u a) * v b) := by
    have hlin (w : Fin d → ℂ) : w = ∑ a : Fin d, ((w a).re • stdRealVec d a +
        (w a).im • stdImagVec d a) := by
      have h2 := congrArg (coordToComplex d) (coord_eq_sum_coordBasis ((coordToComplex d).symm w))
      rw [(coordToComplex d).apply_symm_apply, map_sum, sum_fin_two_mul] at h2
      conv_lhs => rw [h2]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_smul, map_smul, coordToComplex_coordBasis, coordToComplex_coordBasis,
        stdRealBasisVec_even_eq, stdRealBasisVec_odd_eq, coordToComplex_symm_apply,
        coordToComplex_symm_apply]
      have hdiv : (⟨(2 * a.1 + 1) / 2, by omega⟩ : Fin d) = a := Fin.ext (by dsimp; omega)
      simp [hdiv]
    have hcomb (u' v' : Fin d → ℂ) :
        g u' v' = ∑ a : Fin d, ∑ b : Fin d,
          ((u' a).re * (v' b).re * g (stdRealVec d a) (stdRealVec d b) +
           (u' a).re * (v' b).im * g (stdRealVec d a) (stdImagVec d b) +
           (u' a).im * (v' b).re * g (stdImagVec d a) (stdRealVec d b) +
           (u' a).im * (v' b).im * g (stdImagVec d a) (stdImagVec d b)) := by
      rw [← hg_inner]
      have hu' : toT u' = ∑ a : Fin d, ((u' a).re • toT (stdRealVec d a) +
          (u' a).im • toT (stdImagVec d a)) := hlin u'
      have hv' : toT v' = ∑ b : Fin d, ((v' b).re • toT (stdRealVec d b) +
          (v' b).im • toT (stdImagVec d b)) := hlin v'
      rw [hu', hv', sum_inner]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [inner_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hg_inner]; ring
    rw [hcomb u v, hcomb u (Complex.I • v), Complex.ofReal_sum, Complex.ofReal_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hII : g (stdImagVec d a) (stdImagVec d b) = g (stdRealVec d a) (stdRealVec d b) := by
      rw [← complex_I_smul_stdRealVec a, ← complex_I_smul_stdRealVec b, hg_I]
    have hIR : g (stdImagVec d a) (stdRealVec d b) = -g (stdRealVec d a) (stdImagVec d b) := by
      rw [← complex_I_smul_stdRealVec a, ← complex_I_smul_stdRealVec b, hg_I_skew, _root_.neg_neg]
    simp only [h₀, hII, hIR, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  have h0_pos : h₀.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨h0_herm, fun v hv ↦ ?_⟩
    have hskew : g v (Complex.I • v) = 0 := by
      have h := hg_I_skew v v; rw [hg_symm v (Complex.I • v)] at h; linarith
    have hdot : star v ⬝ᵥ h₀ *ᵥ v = ∑ a : Fin d, ∑ b : Fin d, h₀ a b * (conj (v a) * v b) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hdot, ← hg_eq_h0 v v, hskew, Complex.ofReal_zero, mul_zero, sub_zero, ← hg_inner]
    exact Complex.zero_lt_real.mpr (real_inner_self_pos.mpr (hv : toT v ≠ 0))
  obtain ⟨B, ⟨Bu, hBu⟩, hBhB⟩ := exists_mul_conjTranspose_eq_one h0_pos
  let Mmat : Matrix (Fin d) (Fin d) ℂ := Bᴴ
  let Minv : Matrix (Fin d) (Fin d) ℂ := ((Bu⁻¹ : (Matrix (Fin d) (Fin d) ℂ)ˣ) :
    Matrix (Fin d) (Fin d) ℂ)ᴴ
  have hM_mul : Mmat * Minv = 1 := by
    rw [← Matrix.conjTranspose_mul, ← hBu, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.conjTranspose_one]
  have hM_mul' : Minv * Mmat = 1 := by
    rw [← Matrix.conjTranspose_mul, ← hBu, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.conjTranspose_one]
  let M : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ) :=
    ({ toFun := Mmat.mulVec, invFun := Minv.mulVec, map_add' := Mmat.mulVec_add
       map_smul' := fun c v ↦ by simp [Matrix.mulVec_smul]
       left_inv := fun v ↦ by simp [Matrix.mulVec_mulVec, hM_mul']
       right_inv := fun v ↦ by simp [Matrix.mulVec_mulVec, hM_mul] } :
      (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)).toContinuousLinearEquiv
  have hM_herm (u v : Fin d → ℂ) :
      (g (M u) (M v) : ℂ) - Complex.I * (g (M u) (Complex.I • M v) : ℂ) =
        ∑ c : Fin d, conj (u c) * v c := by
    rw [hg_eq_h0 (M u) (M v)]
    have h1 (a b : Fin d) : h₀ a b * (conj (M u a) * M v b) =
        ∑ c : Fin d, ∑ r : Fin d, (B c a * h₀ a b * Bᴴ b r) * (conj (u c) * v r) := by
      change h₀ a b * (conj (∑ c, Bᴴ a c * u c) * (∑ r, Bᴴ b r * v r)) = _
      rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul]; simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_conj]; ring
    simp_rw [h1]
    trans ∑ c : Fin d, ∑ r : Fin d,
        (∑ a : Fin d, ∑ b : Fin d, B c a * h₀ a b * Bᴴ b r) * (conj (u c) * v r)
    · rw [Finset.sum_comm]; conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm]; conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_mul]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hentry (r : Fin d) : ∑ a : Fin d, ∑ b : Fin d, B c a * h₀ a b * Bᴴ b r =
          (1 : Matrix (Fin d) (Fin d) ℂ) c r := by
        rw [← hBhB, Matrix.mul_apply]; simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      simp_rw [hentry, Matrix.one_apply]
      rw [Finset.sum_eq_single c (fun r _ hr ↦ by simp [Ne.symm hr]) (by simp)]; simp
  have hM_std (u v : Fin d → ℂ) : (σ.1 y ![M u, M v] : ℂ) = stdKahlerForm d ![u, v] := by
    have him := congrArg Complex.im (hM_herm u v)
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub, Complex.im_sum] at him
    rw [hg_sigma, stdKahlerForm_apply, ← Complex.ofReal_sum]
    congr 1; rw [him]; exact Finset.sum_congr rfl fun c _ ↦ by simp; ring
  let Rmat : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
    fun j k ↦ (coordToComplex d).symm (M (stdRealBasisVec d k)) j
  let Rinv : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
    fun j k ↦ (coordToComplex d).symm (M.symm (stdRealBasisVec d k)) j
  have hR_mul_inv : Rmat * Rinv = 1 := by
    ext j k
    have h1 := coord_matrix_apply M.toContinuousLinearMap (WithLp.toLp 2 (fun r ↦ Rinv r k)) j
    have h2 : coordToComplex d (WithLp.toLp 2 (fun r ↦ Rinv r k)) = M.symm (stdRealBasisVec d k) :=
      (coordToComplex d).symm.injective (by ext r; simp [Rinv])
    rw [h2, ContinuousLinearEquiv.coe_coe, M.apply_symm_apply, ← coordToComplex_coordBasis,
      (coordToComplex d).symm_apply_apply] at h1
    rw [Matrix.mul_apply, Matrix.one_apply, ← coordBasis_apply k j, h1]; rfl
  have hR_orth : Rmatᵀ * kahlerMetricMat hσ x * Rmat = 1 := by
    ext j k
    have hre := congrArg Complex.re (hM_herm (stdRealBasisVec d j) (stdRealBasisVec d k))
    rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum] at hre
    simp only [zero_mul, mul_zero, sub_zero] at hre
    have hinner_std : ∑ c : Fin d, (conj (stdRealBasisVec d j c) * stdRealBasisVec d k c).re =
        if j = k then 1 else 0 := by
      have hcc (r : Fin (2 * d)) (c : Fin d) :
          (stdRealBasisVec d r c).re = coordBasis r ⟨2 * c.1, by omega⟩ ∧
          (stdRealBasisVec d r c).im = coordBasis r ⟨2 * c.1 + 1, by omega⟩ := by
        rw [← coordToComplex_coordBasis, coordToComplex_apply]; exact ⟨rfl, rfl⟩
      have hterm (c : Fin d) : (conj (stdRealBasisVec d j c) * stdRealBasisVec d k c).re =
          coordBasis j ⟨2 * c.1, by omega⟩ * coordBasis k ⟨2 * c.1, by omega⟩ +
          coordBasis j ⟨2 * c.1 + 1, by omega⟩ * coordBasis k ⟨2 * c.1 + 1, by omega⟩ := by
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add,
          (hcc j c).1, (hcc j c).2, (hcc k c).1, (hcc k c).2]
      simp_rw [hterm]
      rw [← sum_fin_two_mul (fun r ↦ coordBasis j r * coordBasis k r)]
      simp_rw [coordBasis_apply]
      rw [Finset.sum_eq_single j (fun r _ hr ↦ by simp [hr]) (by simp)]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    have hM_exp (r : Fin (2 * d)) :
        M (stdRealBasisVec d r) = ∑ s : Fin (2 * d), Rmat s r • stdRealBasisVec d s := by
      have h2 := congrArg (coordToComplex d)
        (coord_eq_sum_coordBasis ((coordToComplex d).symm (M (stdRealBasisVec d r))))
      rw [(coordToComplex d).apply_symm_apply, map_sum] at h2
      exact h2.trans (Finset.sum_congr rfl fun s _ ↦ by rw [map_smul, coordToComplex_coordBasis])
    have hexp : g (M (stdRealBasisVec d j)) (M (stdRealBasisVec d k)) =
        ∑ r : Fin (2 * d), ∑ s : Fin (2 * d), Rmat r j * kahlerMetricMat hσ x r s * Rmat s k := by
      rw [← hg_inner, show toT (M (stdRealBasisVec d j)) =
          ∑ r, Rmat r j • toT (stdRealBasisVec d r) from hM_exp j,
        show toT (M (stdRealBasisVec d k)) =
          ∑ s, Rmat s k • toT (stdRealBasisVec d s) from hM_exp k, sum_inner]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [inner_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right, ← kahlerMetricMat_eq_inner hσ hx r s]; ring
    rw [Matrix.one_apply, ← hinner_std, ← hre, hexp]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  have hRRt : Rmat * Rmatᵀ = kahlerInvMetricMat hσ x := by
    have h1 : Rmatᵀ * kahlerMetricMat hσ x = Rinv := by
      calc Rmatᵀ * kahlerMetricMat hσ x = (Rmatᵀ * kahlerMetricMat hσ x * Rmat) * Rinv := by
            rw [Matrix.mul_assoc, hR_mul_inv, Matrix.mul_one]
        _ = Rinv := by rw [hR_orth, Matrix.one_mul]
    have h2 : kahlerMetricMat hσ x * (Rmat * Rmatᵀ) = 1 := by
      have ht := congrArg Matrix.transpose h1
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, kahlerMetricMat_symm hσ hx] at ht
      rw [← Matrix.mul_assoc, ht, ← Matrix.transpose_mul, hR_mul_inv, Matrix.transpose_one]
    rw [← Matrix.one_mul (Rmat * Rmatᵀ), ← kahlerInvMetricMat_mul hσ hx, Matrix.mul_assoc, h2,
      Matrix.mul_one]
  let Φ : (Fin d → ℂ) → (Fin d → ℂ) := fun w ↦ y.1 + M w
  let V_ℂ : Opens (Fin d → ℂ) := ⟨Φ ⁻¹' (U_ℂ : Set (Fin d → ℂ)),
    U_ℂ.isOpen.preimage (continuous_const.add M.continuous)⟩
  have h0V : (0 : Fin d → ℂ) ∈ V_ℂ := by simp [V_ℂ, Φ]
  let f : V_ℂ → U_ℂ := fun w ↦ ⟨Φ w.1, w.2⟩
  have hΦ_cd : ContDiff ℂ ∞ Φ := contDiff_const.add M.contDiff
  have hf_hol : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact hΦ_cd.contMDiff.comp (contMDiff_subtype_val (I := 𝓘(ℂ, Fin d → ℂ)) (U := V_ℂ))
  have hfR : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f := by
    simpa only [modelWithCornersSelf_restrictScalars] using hf_hol.restrictScalars ℝ
  have hmfC (w : V_ℂ) : mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) f w = M.toContinuousLinearMap := by
    have h1 := mfderiv_comp (I := 𝓘(ℂ, Fin d → ℂ)) (I' := 𝓘(ℂ, Fin d → ℂ)) (I'' := 𝓘(ℂ, Fin d → ℂ))
      w ((contMDiff_subtype_val (I := 𝓘(ℂ, Fin d → ℂ)) (n := ∞) (U := U_ℂ)).mdifferentiableAt
        (by simp)) (hf_hol.mdifferentiableAt (by simp))
    have h2 := mfderiv_comp (I := 𝓘(ℂ, Fin d → ℂ)) (I' := 𝓘(ℂ, Fin d → ℂ)) (I'' := 𝓘(ℂ, Fin d → ℂ))
      w (hΦ_cd.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := 𝓘(ℂ, Fin d → ℂ)) (n := ∞) (U := V_ℂ)).mdifferentiableAt
        (by simp))
    have hΦd : mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Φ w.1 = M.toContinuousLinearMap := by
      rw [mfderiv_eq_fderiv]
      exact ((hasFDerivAt_const y.1 w.1).add M.hasFDerivAt).fderiv.trans (zero_add _)
    ext v
    have h12 := congrArg (fun L ↦ L v) (h1.symm.trans h2)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Manifold.mfderiv_subtype_val, Manifold.mfderiv_subtype_val, hΦd] at h12
    simp only [ContinuousLinearEquiv.coe_coe, Manifold.tangentSpaceOpenEquiv_apply] at h12
    exact h12
  have hf_loc : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f := fun w ↦
    isLocalDiffeomorphAt_of_mfderiv_eq hf_hol.contMDiffOn isOpen_univ (Set.mem_univ w)
      ((ModelWithCorners.isInteriorPoint_iff (I := 𝓘(ℂ, Fin d → ℂ))).mpr (by
        rw [(isOpen_extChartAt_target w).interior_eq]; exact mem_extChartAt_target w))
      (by simp) (e := M) (hmfC w).symm
  have hmfR (w : V_ℂ) (v : Fin d → ℂ) :
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f w v : Fin d → ℂ) = M v := by
    have h1 := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin d → ℂ)) (I'' := 𝓘(ℝ, Fin d → ℂ))
      w ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) (U := U_ℂ)).mdifferentiableAt
        (by simp)) (hfR.mdifferentiableAt (by simp))
    have h2 := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin d → ℂ)) (I'' := 𝓘(ℝ, Fin d → ℂ))
      w ((hΦ_cd.restrict_scalars ℝ).contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) (U := V_ℂ)).mdifferentiableAt
        (by simp))
    have hΦd : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ w.1 =
        M.toContinuousLinearMap.restrictScalars ℝ := by
      rw [mfderiv_eq_fderiv]
      exact ((hasFDerivAt_const y.1 w.1).add
        (M.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).fderiv.trans (zero_add _)
    let vT : TangentSpace 𝓘(ℝ, Fin d → ℂ) w := v
    have h12 := congrArg (fun L ↦ L vT) (h1.symm.trans h2)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Manifold.mfderiv_subtype_val, Manifold.mfderiv_subtype_val, hΦd] at h12
    simp only [ContinuousLinearEquiv.coe_coe, Manifold.tangentSpaceOpenEquiv_apply] at h12
    exact h12
  have hbij (w : V_ℂ) : Function.Bijective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f w) :=
    ⟨fun u₁ u₂ h ↦ M.injective ((hmfR w u₁).symm.trans (h.trans (hmfR w u₂))),
      fun v ↦ ⟨M.symm v, (hmfR w (M.symm v)).trans (M.apply_symm_apply v)⟩⟩
  let σV : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) V_ℂ := SmoothForm.mpullback f hfR σ
  let hσV : σV.IsKahler (Fin d → ℂ) := hσ.mpullback_of_isLocalDiffeomorph hf_loc
  refine ⟨M, hRRt, fun k φ ψ ↦ ?_⟩
  have h0f : f ⟨0, h0V⟩ = y := Subtype.ext (by simp [f, Φ])
  have hpb := mpullback_kahlerPointwiseInner hf_hol hσV hσ rfl hbij φ ψ ⟨0, h0V⟩
  rw [h0f] at hpb
  have hflat (u v : Fin d → ℂ) : (σV.1 ⟨0, h0V⟩ ![u, v] : ℂ) = stdKahlerForm d ![u, v] := by
    change ((SmoothForm.mpullback f hfR σ).1 ⟨0, h0V⟩ ![u, v] : ℂ) = _
    rw [SmoothForm.coe_mpullback, mpullback_apply, h0f]
    have harg : (fun i : Fin 2 ↦
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f ⟨0, h0V⟩ (![u, v] i) : Fin d → ℂ)) =
        ![M u, M v] := by
      ext i; fin_cases i
      · exact hmfR ⟨0, h0V⟩ u
      · exact hmfR ⟨0, h0V⟩ v
    change ((σ.1 y) (fun i ↦ (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f ⟨0, h0V⟩
      (![u, v] i) : Fin d → ℂ)) : ℂ) = _
    rw [harg]; exact hM_std u v
  rw [← hpb, kahlerPointwiseInner_eq_hermFormInner hσV _ _ ⟨0, h0V⟩ hflat]
  have hpull (η : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ k) :
      ((SmoothForm.mpullback f hfR η).1 ⟨0, h0V⟩ : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) =
        (η.1 y : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ).compContinuousLinearMap
          (M.toContinuousLinearMap.restrictScalars ℝ) := by
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [SmoothForm.coe_mpullback, mpullback_apply, h0f]
    change η.1 y (fun i ↦ (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f ⟨0, h0V⟩ (v i) : Fin d → ℂ)) =
      η.1 y (fun i ↦ M (v i))
    congr 1; funext i; exact hmfR ⟨0, h0V⟩ (v i)
  rw [hpull φ, hpull ψ]

private lemma sum_eq_zero_of_eigenvectors {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (D : V →ₗ[ℂ] V) (s : Finset ι) (f : ι → V) (lam : ι → ℂ) (c : ℂ)
    (hf : ∀ i ∈ s, D (f i) = lam i • f i) (hc : ∀ i ∈ s, c ≠ lam i)
    (hD : D (∑ i ∈ s, f i) = c • ∑ i ∈ s, f i) : ∑ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a s ha ih =>
    have hD_ins : D (f a + ∑ i ∈ s, f i) = c • (f a + ∑ i ∈ s, f i) := by
      simpa only [Finset.sum_insert ha] using hD
    let g : ι → V := fun i ↦ (lam a - lam i) • f i
    have hga (i : ι) (hi : i ∈ s) : D (g i) = lam i • g i := by
      change D ((lam a - lam i) • f i) = lam i • ((lam a - lam i) • f i)
      rw [map_smul, hf i (Finset.mem_insert_of_mem hi), smul_comm]
    have hsum_g : ∑ i ∈ s, g i = (lam a • (f a + ∑ i ∈ s, f i)) - D (f a + ∑ i ∈ s, f i) := by
      rw [map_add, hf a (Finset.mem_insert_self a s), smul_add, add_sub_add_left_eq_sub,
        map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hf i (Finset.mem_insert_of_mem hi), ← sub_smul]
    have hDg : D (∑ i ∈ s, g i) = c • ∑ i ∈ s, g i := by
      rw [hsum_g, hD_ins, ← sub_smul, map_smul, hD_ins, smul_comm]
    have hg0 := ih g hga (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)) hDg
    rw [hsum_g, hD_ins, ← sub_smul] at hg0
    rw [Finset.sum_insert ha]
    exact (smul_eq_zero.mp hg0).resolve_left
      (sub_ne_zero.mpr (hc a (Finset.mem_insert_self a s)).symm)

private lemma alternatingDerivation_intDzBar {d k : ℕ} (a : Fin d)
    (β : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    (complexJ0 d).alternatingDerivation (intDzBar a β) =
      intDzBar a ((complexJ0 d).alternatingDerivation β) + Complex.I • intDzBar a β := by
  have hcurry (w : Fin d → ℂ) (v : Fin k → Fin d → ℂ) :
      (complexJ0 d).alternatingDerivation (β.curryLeft w) v =
        (complexJ0 d).alternatingDerivation β (Matrix.vecCons w v) -
          β (Matrix.vecCons (Complex.I • w) v) := by
    rw [ContinuousLinearMap.alternatingDerivation_apply,
      ContinuousLinearMap.alternatingDerivation_apply, Fin.sum_univ_succ]
    have h0 : Function.update (Matrix.vecCons w v) 0 (complexJ0 d (Matrix.vecCons w v 0)) =
        Matrix.vecCons (Complex.I • w) v := by
      ext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => simp
    have hs (j : Fin k) :
        Function.update (Matrix.vecCons w v) j.succ (complexJ0 d (Matrix.vecCons w v j.succ)) =
          Matrix.vecCons w (Function.update v j (complexJ0 d (v j))) := by
      ext i; cases i using Fin.cases with
      | zero => rfl
      | succ m =>
        by_cases hjm : m = j
        · subst hjm; simp
        · simp [hjm]
    simp_rw [h0, hs]
    change ∑ j : Fin k, β (Matrix.vecCons w (Function.update v j (complexJ0 d (v j)))) = _
    ring
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    intDzBar_apply, ContinuousLinearMap.alternatingDerivation_apply]
  have h1 := hcurry (stdRealVec d a) v; have h2 := hcurry (stdImagVec d a) v
  rw [ContinuousLinearMap.alternatingDerivation_apply] at h1 h2
  have hI2 : Complex.I • stdImagVec d a = -stdRealVec d a := by
    rw [← complex_I_smul_stdRealVec a, smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [complex_I_smul_stdRealVec a] at h1; rw [hI2] at h2
  have hneg : β (Matrix.vecCons (-stdRealVec d a) v) = -β (Matrix.vecCons (stdRealVec d a) v) := by
    have h := β.map_update_neg (Matrix.vecCons (stdRealVec d a) v) 0 (stdRealVec d a)
    have hu1 : Function.update (Matrix.vecCons (stdRealVec d a) v) 0 (-stdRealVec d a) =
        Matrix.vecCons (-stdRealVec d a) v := by ext i; cases i using Fin.cases <;> simp
    have hu2 : Function.update (Matrix.vecCons (stdRealVec d a) v) 0 (stdRealVec d a) =
        Matrix.vecCons (stdRealVec d a) v := by ext i; cases i using Fin.cases <;> simp
    rw [hu1, hu2] at h; exact h
  rw [hneg, sub_neg_eq_add] at h2
  simp only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  change (1 / 2 : ℂ) * ((∑ x : Fin k, (β.curryLeft (stdRealVec d a))
      (Function.update v x (complexJ0 d (v x)))) +
      Complex.I * ∑ x : Fin k, (β.curryLeft (stdImagVec d a))
        (Function.update v x (complexJ0 d (v x)))) = _
  rw [h1, h2]; simp only [ContinuousLinearMap.alternatingDerivation_apply]
  ring_nf; simp [Complex.I_sq]; ring

private lemma intDzBar_eq_zero_of_type_zero {d p : ℕ} (a : Fin d)
    {β : (Fin d → ℂ) [⋀^Fin (p + 1)]→L[ℝ] ℂ} (hβ : β.IsOfType (complexJ0 d) (p + 1) 0) :
    intDzBar a β = 0 := by
  have heig : (complexJ0 d).alternatingDerivation (intDzBar a β) =
      (((p + 2 : ℕ) : ℂ) * Complex.I) • intDzBar a β := by
    rw [alternatingDerivation_intDzBar, hβ.alternatingDerivation_eq, map_smul]
    ext v; simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]; push_cast; ring
  let ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) ℂ p :=
    ⟨fun _ ↦ intDzBar a β, (isSmoothForm_modelSpace_iff.mpr contDiff_const).mem_smoothBundleForms⟩
  let f : ℕ × ℕ → (Fin d → ℂ) [⋀^Fin p]→L[ℝ] ℂ := fun pq ↦
    (((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).typeProjection pq.1 pq.2 ψ).1 0 :
      (Fin d → ℂ) [⋀^Fin p]→L[ℝ] ℂ)
  have hsum : ∑ pq ∈ Finset.antidiagonal p, f pq = intDzBar a β := by
    have h := congrArg (fun η : SmoothForm 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) ℂ p ↦ η.1 0)
      ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).sum_typeProjection ψ)
    change _ = ψ.1 0; rw [← h]; ext w
    have hsum_sf (s : Finset (ℕ × ℕ))
        (g : ℕ × ℕ → SmoothForm 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) ℂ p) :
        (∑ pq ∈ s, g pq).1 0 w = ∑ pq ∈ s, (g pq).1 0 w := by
      classical
      induction s using Finset.induction_on with
      | empty => simp; rfl
      | @insert b s hb ih =>
        rw [Finset.sum_insert hb, Finset.sum_insert hb, ← ih]; rfl
    exact (ContinuousAlternatingMap.sum_apply _ _).trans (hsum_sf _ _).symm
  let D : ((Fin d → ℂ) [⋀^Fin p]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin d → ℂ) [⋀^Fin p]→L[ℝ] ℂ) :=
    { toFun := (complexJ0 d).alternatingDerivation
      map_add' := fun α₁ α₂ ↦ map_add _ α₁ α₂
      map_smul' := fun c α ↦ map_smul _ c α }
  rw [← hsum]
  refine sum_eq_zero_of_eigenvectors D (Finset.antidiagonal p) f
    (fun pq ↦ (((pq.1 : ℂ) - pq.2) * Complex.I)) (((p + 2 : ℕ) : ℂ) * Complex.I)
    (fun pq hpq ↦ by
      have h := ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).isOfType_typeProjection
        (Finset.mem_antidiagonal.mp hpq) ψ).apply 0
      rw [toEndomorphism_ofComplexManifold] at h; exact h.alternatingDerivation_eq)
    (fun pq hpq hc ↦ by
      have hdeg := Finset.mem_antidiagonal.mp hpq
      have hre := congrArg Complex.re (mul_right_cancel₀ Complex.I_ne_zero hc)
      simp only [Complex.natCast_re, Complex.sub_re] at hre
      have h1 : (pq.1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show pq.1 ≤ p by omega)
      have h2 : (0 : ℝ) ≤ (pq.2 : ℝ) := Nat.cast_nonneg _
      have h3 : ((p + 2 : ℕ) : ℝ) = (p : ℝ) + 2 := by push_cast; ring
      linarith)
    (by change (complexJ0 d).alternatingDerivation (∑ pq ∈ Finset.antidiagonal p, f pq) = _
        rw [hsum]; exact heig)

private lemma comp_complexLinear_isOfType {d k p q : ℕ} (M : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
    {α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ} (hα : α.IsOfType (complexJ0 d) p q) :
    (α.compContinuousLinearMap (M.restrictScalars ℝ)).IsOfType (complexJ0 d) p q := by
  refine ContinuousAlternatingMap.isOfType_iff.mpr
    ⟨(ContinuousAlternatingMap.isOfType_iff.mp hα).1, ?_⟩
  ext v
  simp only [ContinuousLinearMap.alternatingDerivation_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousLinearMap.coe_restrictScalars']
  have hcomm (i : Fin k) :
      (fun j ↦ M (Function.update v i (complexJ0 d (v i)) j)) =
        Function.update (fun j ↦ M (v j)) i (complexJ0 d (M (v i))) := by
    funext j; by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; exact M.map_smul Complex.I (v j)
    · simp only [Function.update_of_ne hji]
  have hder := congrArg (fun A : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ ↦ A (fun j ↦ M (v j)))
    hα.alternatingDerivation_eq
  rw [ContinuousLinearMap.alternatingDerivation_apply, ContinuousAlternatingMap.smul_apply] at hder
  change ∑ i : Fin k, α (fun j ↦ M (Function.update v i (complexJ0 d (v i)) j)) =
    (((p : ℂ) - q) * Complex.I) • α (fun j ↦ M (v j))
  rw [← hder]; exact Finset.sum_congr rfl fun i _ ↦ congrArg α (hcomm i)

private lemma comp_wedgeOne {d k : ℕ} (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (η : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    (wedgeOne η α).compContinuousLinearMap L =
      wedgeOne (η.compContinuousLinearMap L) (α.compContinuousLinearMap L) := by
  ext v; simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeOne_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (L ∘ ![v i] : Fin 1 → Fin d → ℂ) = ![L (v i)] from by ext j; fin_cases j; rfl]; rfl

private lemma comp_smul_alt {d k : ℕ} (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (z : ℂ)
    (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    (z • α).compContinuousLinearMap L = z • (α.compContinuousLinearMap L) :=
  ContinuousAlternatingMap.ext fun _ ↦ by
    simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]

private lemma comp_add_alt {d k : ℕ} (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (α β : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    (α + β).compContinuousLinearMap L =
      α.compContinuousLinearMap L + β.compContinuousLinearMap L :=
  ContinuousAlternatingMap.ext fun _ ↦ by
    simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]

private lemma comp_zero_alt {d k : ℕ} (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    (0 : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ).compContinuousLinearMap L = 0 :=
  ContinuousAlternatingMap.ext fun _ ↦ by
    simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]

/-- Quadratic principal symbol identity for `localDolbeaultLaplacian`:
`∑_{j, k} ξ_j ξ_k T_{jk}(x) = -((1 / 2) ∑_{j, k} (G(x)⁻¹)_{jk} ξ_j ξ_k) • id`. -/
theorem laplacianLeadOp_quad_eq (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ)
    {x : CoordinateSpace (2 * d)} (hx : x ∈ chartDom U_ℂ) (ξ : CoordinateSpace (2 * d)) :
    ∑ j : Fin (2 * d), ∑ k : Fin (2 * d),
        ((ξ j * ξ k : ℝ) : ℂ) • laplacianLeadOp hσ p q x j k =
      -(((1 / 2 : ℝ) * ∑ j : Fin (2 * d), ∑ k : Fin (2 * d),
          kahlerInvMetricMat hσ x j k * ξ j * ξ k : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ (TypeFormFiber d p q) := by
  by_cases hbd : p ≤ d ∧ q ≤ d
  · obtain ⟨M, hRRt, hM_inner⟩ := exists_unitary_frame_at hσ hx
    let y : U_ℂ := ⟨coordToComplex d x, hx⟩
    let MR : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := M.toContinuousLinearMap.restrictScalars ℝ
    let Rmat : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
      fun j k ↦ (coordToComplex d).symm (M (stdRealBasisVec d k)) j
    let η : CoordinateSpace (2 * d) := WithLp.toLp 2 (Rmatᵀ.mulVec (fun r ↦ ξ r))
    have hη_sq : ∑ r : Fin (2 * d), (η r) ^ 2 =
        ∑ j : Fin (2 * d), ∑ k : Fin (2 * d), kahlerInvMetricMat hσ x j k * ξ j * ξ k := by
      have h1 (r : Fin (2 * d)) : (η r) ^ 2 =
          ∑ j : Fin (2 * d), ∑ k : Fin (2 * d), (Rmat j r * Rmat k r) * (ξ j * ξ k) := by
        change (∑ j, Rmat j r * ξ j) ^ 2 = _
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      simp_rw [h1]
      trans ∑ j : Fin (2 * d), ∑ k : Fin (2 * d),
          (∑ r : Fin (2 * d), Rmat j r * Rmat k r) * (ξ j * ξ k)
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_mul]
      · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        have hjk : ∑ r : Fin (2 * d), Rmat j r * Rmat k r = kahlerInvMetricMat hσ x j k := by
          change (Rmat * Rmatᵀ) j k = _; rw [hRRt]
        rw [hjk]; ring
    have hxi01_pull : (xiForm01 d ξ).compContinuousLinearMap MR = xiForm01 d η := by
      have hsum_eq : (xiForm10 d ξ).compContinuousLinearMap MR +
            (xiForm01 d ξ).compContinuousLinearMap MR = xiForm10 d η + xiForm01 d η := by
        ext v; rw [show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl]
        simp only [ContinuousAlternatingMap.add_apply,
          ContinuousAlternatingMap.compContinuousLinearMap_apply]
        rw [show (MR ∘ ![v 0] : Fin 1 → Fin d → ℂ) = ![M (v 0)] from by ext i; fin_cases i; rfl,
          xiForm10_add_xiForm01_apply, xiForm10_add_xiForm01_apply]; congr 1
        rw [PiLp.inner_apply, PiLp.inner_apply]
        have hMv (j : Fin (2 * d)) : (coordToComplex d).symm (M (v 0)) j =
            Rmat.mulVec (fun k ↦ (coordToComplex d).symm (v 0) k) j := by
          have hc := coord_matrix_apply M.toContinuousLinearMap ((coordToComplex d).symm (v 0)) j
          rw [(coordToComplex d).apply_symm_apply] at hc; exact hc
        simp only [RCLike.inner_apply, conj_trivial, hMv, η, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hdiff : (xiForm01 d ξ).compContinuousLinearMap MR - xiForm01 d η =
          xiForm10 d η - (xiForm10 d ξ).compContinuousLinearMap MR :=
        sub_eq_sub_iff_add_eq_add.mpr (by
          rw [add_comm ((xiForm01 d ξ).compContinuousLinearMap MR)]; exact hsum_eq)
      have h1 : (complexJ0 d).alternatingDerivation
            ((xiForm01 d ξ).compContinuousLinearMap MR - xiForm01 d η) =
          (-Complex.I) • ((xiForm01 d ξ).compContinuousLinearMap MR - xiForm01 d η) := by
        rw [map_sub, (comp_complexLinear_isOfType M.toContinuousLinearMap
            (xiForm01_isOfType d ξ)).alternatingDerivation_eq,
          (xiForm01_isOfType d η).alternatingDerivation_eq]
        ext v; simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul]; ring
      have h2 : (complexJ0 d).alternatingDerivation
            ((xiForm01 d ξ).compContinuousLinearMap MR - xiForm01 d η) =
          Complex.I • ((xiForm01 d ξ).compContinuousLinearMap MR - xiForm01 d η) := by
        rw [hdiff, map_sub, (xiForm10_isOfType d η).alternatingDerivation_eq,
          (comp_complexLinear_isOfType M.toContinuousLinearMap
            (xiForm10_isOfType d ξ)).alternatingDerivation_eq]
        ext v; simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul]; ring
      have hzero : (2 * Complex.I) • ((xiForm01 d ξ).compContinuousLinearMap MR - xiForm01 d η) =
          0 := by
        ext v
        have hv := congrArg (fun A : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ ↦ A v)
          (sub_eq_zero.mpr (h2.symm.trans h1))
        simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul] at hv ⊢
        change _ = (0 : ℂ); change _ = (0 : ℂ) at hv; linear_combination hv
      exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left
        (mul_ne_zero two_ne_zero Complex.I_ne_zero))
    let c : Fin d → ℂ := fun a ↦
      (1 / 2 : ℂ) * ((η ⟨2 * a.1, by omega⟩ : ℂ) + Complex.I * (η ⟨2 * a.1 + 1, by omega⟩ : ℂ))
    have hc_sq : (2 : ℂ) * ∑ a : Fin d, conj (c a) * c a =
        (((1 / 2 : ℝ) * ∑ r : Fin (2 * d), (η r) ^ 2 : ℝ) : ℂ) := by
      rw [sum_fin_two_mul, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [c, map_mul, map_div₀, map_one, map_ofNat, map_add, Complex.conj_ofReal,
        Complex.conj_I, Complex.ofReal_add, Complex.ofReal_pow]; ring_nf; simp [Complex.I_sq]; ring
    have hT_raw {k l : ℕ} (hkl : (k + 1) + l = 2 * d)
        (β : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
        let γ : (Fin d → ℂ) [⋀^Fin (l + 1)]→L[ℝ] ℂ :=
          wedgeOne (xiForm10 d ξ) ((complexHodgeStar hσ hkl (constSmoothForm U_ℂ β)).1 y)
        (((-complexHodgeStar hσ (show (l + 1) + k = 2 * d by omega)
            (constSmoothForm U_ℂ γ)).1 y : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)).compContinuousLinearMap
            MR =
          (-2 : ℂ) • ∑ a : Fin d, conj (c a) • intDzBar a (β.compContinuousLinearMap MR) := by
      intro γ
      let lhs := (((-complexHodgeStar hσ (show (l + 1) + k = 2 * d by omega)
        (constSmoothForm U_ℂ γ)).1 y : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)).compContinuousLinearMap MR
      let rhs := (-2 : ℂ) • ∑ a : Fin d, conj (c a) • intDzBar a (β.compContinuousLinearMap MR)
      let α₀ : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ :=
        (lhs - rhs).compContinuousLinearMap (M.symm.toContinuousLinearMap.restrictScalars ℝ)
      have hα₀ : α₀.compContinuousLinearMap MR = lhs - rhs := by
        ext v; simp only [α₀, MR, ContinuousAlternatingMap.compContinuousLinearMap_apply,
          ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
          Function.comp_def, ContinuousLinearEquiv.symm_apply_apply]
      have hinner_eq : hermFormInner (lhs - rhs) lhs = hermFormInner (lhs - rhs) rhs := by
        rw [← hα₀]
        have h1 : hermFormInner (α₀.compContinuousLinearMap MR) lhs =
            kahlerPointwiseInner hσ (constSmoothForm U_ℂ α₀)
              (-complexHodgeStar hσ (show (l + 1) + k = 2 * d by omega) (constSmoothForm U_ℂ γ))
              y := by
          have hm := (hM_inner k (constSmoothForm U_ℂ α₀)
            (-complexHodgeStar hσ (show (l + 1) + k = 2 * d by omega) (constSmoothForm U_ℂ γ))).symm
          change hermFormInner (((constSmoothForm U_ℂ α₀).1 y :
            (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ).compContinuousLinearMap MR) lhs = _ at hm
          rwa [show ((constSmoothForm U_ℂ α₀).1 y : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) = α₀ from
            constSmoothForm_apply U_ℂ α₀ y] at hm
        have h2 : kahlerPointwiseInner hσ (constSmoothForm U_ℂ (wedgeOne (xiForm01 d ξ) α₀))
              (constSmoothForm U_ℂ β) y =
            hermFormInner ((wedgeOne (xiForm01 d ξ) α₀).compContinuousLinearMap MR)
              (β.compContinuousLinearMap MR) := by
          have hm := hM_inner (k + 1) (constSmoothForm U_ℂ (wedgeOne (xiForm01 d ξ) α₀))
            (constSmoothForm U_ℂ β)
          rwa [show ((constSmoothForm U_ℂ (wedgeOne (xiForm01 d ξ) α₀)).1 y :
                (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) = wedgeOne (xiForm01 d ξ) α₀ from
              constSmoothForm_apply U_ℂ _ y,
            show ((constSmoothForm U_ℂ β).1 y : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) = β from
              constSmoothForm_apply U_ℂ β y] at hm
        rw [h1, kahlerPointwiseInner_neg_star_wedge_star hσ hkl hx ξ α₀ β, h2, comp_wedgeOne,
          hxi01_pull, show xiForm01 d η = ∑ a : Fin d, c a • dzBarForm d a from rfl,
          wedgeOne_sum_left]
        simp_rw [wedgeOne_smul_left, ← extDzBar_apply]
        have hL' : hermFormInner (∑ a : Fin d, c a • extDzBar a (α₀.compContinuousLinearMap MR))
              (β.compContinuousLinearMap MR) =
            ∑ a : Fin d, conj (c a) * hermFormInner (extDzBar a (α₀.compContinuousLinearMap MR))
              (β.compContinuousLinearMap MR) := by
          change inner ℂ (formCoords d (k + 1) _) _ = _
          simp only [map_sum, map_smul, sum_inner, inner_smul_left]; rfl
        have hR' : hermFormInner (α₀.compContinuousLinearMap MR) rhs =
            (-2 : ℂ) * ∑ a : Fin d, conj (c a) * hermFormInner (α₀.compContinuousLinearMap MR)
              (intDzBar a (β.compContinuousLinearMap MR)) := by
          change inner ℂ _ (formCoords d k _) = _
          simp only [rhs, map_smul, map_sum, inner_smul_right, inner_sum]; rfl
        rw [hL', hR', ← Finset.sum_neg_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hermFormInner_extDzBar, show hermFormInner (α₀.compContinuousLinearMap MR)
            ((2 : ℂ) • intDzBar a (β.compContinuousLinearMap MR)) =
            2 * hermFormInner (α₀.compContinuousLinearMap MR)
              (intDzBar a (β.compContinuousLinearMap MR)) from by
          change inner ℂ _ (formCoords d k _) = _; rw [map_smul, inner_smul_right]; rfl]; ring
      have hself0 : hermFormInner (lhs - rhs) (lhs - rhs) = 0 := by
        have hsub : hermFormInner (lhs - rhs) (lhs - rhs) =
            hermFormInner (lhs - rhs) lhs - hermFormInner (lhs - rhs) rhs := by
          change inner ℂ (formCoords d k (lhs - rhs)) (formCoords d k (lhs - rhs)) = _
          rw [map_sub, inner_sub_right]; rfl
        rw [hsub, hinner_eq, sub_self]
      have hns0 : hermFormNormSq (lhs - rhs) = 0 := by
        have h1 := hermFormInner_self (lhs - rhs)
        rw [hself0] at h1; exact Complex.ofReal_eq_zero.mp h1.symm
      exact sub_eq_zero.mp ((hermFormNormSq_eq_zero_iff (lhs - rhs)).mp hns0)
    have hT_adj {q' : ℕ} (hq'1 : q' + 1 ≤ d) (w : TypeFormFiber d p (q' + 1)) :
        (typeFormIncl d p q' (delBarAdjSymbol hσ p q' x ξ w)).compContinuousLinearMap MR =
          (-2 : ℂ) • ∑ a : Fin d, conj (c a) •
            intDzBar a ((typeFormIncl d p (q' + 1) w).compContinuousLinearMap MR) := by
      let l := (d - (q' + 1)) + (d - p)
      have hkl : (p + (q' + 1)) + l = 2 * d := by omega
      have hlk : (l + 1) + (p + q') = 2 * d := by omega
      let γ : (Fin d → ℂ) [⋀^Fin (l + 1)]→L[ℝ] ℂ :=
        wedgeOne (xiForm10 d ξ)
          ((complexHodgeStar hσ hkl (constSmoothForm U_ℂ (typeFormIncl d p (q' + 1) w))).1 y)
      let res : (Fin d → ℂ) [⋀^Fin (p + q')]→L[ℝ] ℂ :=
        (complexHodgeStar hσ hlk (constSmoothForm U_ℂ γ)).1 y
      have hraw : (-res).compContinuousLinearMap MR =
          (-2 : ℂ) • ∑ a : Fin d, conj (c a) •
            intDzBar a ((typeFormIncl d p (q' + 1) w).compContinuousLinearMap MR) :=
        hT_raw hkl (typeFormIncl d p (q' + 1) w)
      have hraw_ty : (-res).IsOfType (complexJ0 d) p q' := by
        have hr_ty : ((-2 : ℂ) • ∑ a : Fin d, conj (c a) •
            intDzBar a ((typeFormIncl d p (q' + 1) w).compContinuousLinearMap MR)).IsOfType
            (complexJ0 d) p q' := by
          refine Submodule.smul_mem (typeFormSubmodule d p q') _
            (Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ ?_)
          refine ContinuousAlternatingMap.isOfType_iff.mpr ⟨rfl, ?_⟩
          rw [alternatingDerivation_intDzBar, (comp_complexLinear_isOfType M.toContinuousLinearMap
              (typeFormIncl_isOfType d p (q' + 1) w)).alternatingDerivation_eq, map_smul]
          ext v; simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
            smul_eq_mul]; push_cast; ring
        have hcomp := comp_complexLinear_isOfType M.symm.toContinuousLinearMap (hraw ▸ hr_ty)
        have heq : ((-res).compContinuousLinearMap MR).compContinuousLinearMap
            (M.symm.toContinuousLinearMap.restrictScalars ℝ) = -res := by
          ext v
          change -(res (fun i ↦ M (M.symm (v i)))) = -(res v)
          congr 2; funext i; exact M.apply_symm_apply (v i)
        rw [heq] at hcomp; exact hcomp
      have hproj : delBarAdjSymbol hσ p q' x ξ w = typeFormProj d p q' (-res) := by
        have hst := hodgeStarOp_apply hσ hlk (constSmoothForm U_ℂ γ) hx
        have hst_w := hodgeStarOp_apply hσ hkl
          (constSmoothForm U_ℂ (typeFormIncl d p (q' + 1) w)) hx
        have harg : altFormToFiber d (l + 1) γ = ∑ r : Fin (2 * d), (ξ r : ℂ) • delDirOp d l r
            (hodgeStarOp hσ hkl x (typeToAltCLM d p (q' + 1) w)) := by
          let βs : (Fin d → ℂ) [⋀^Fin l]→L[ℝ] ℂ :=
            (complexHodgeStar hσ hkl (constSmoothForm U_ℂ (typeFormIncl d p (q' + 1) w))).1 y
          change altFormToFiber d (l + 1) (wedgeOne (xiForm10 d ξ) βs) = _
          rw [← sum_delDirAlt_eq_wedgeOne, map_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [altFormToFiber_smul, delDirOp_apply, typeToAltCLM_apply]
          have hst_w' : hodgeStarOp hσ hkl x
              (altFormToFiber d (p + (q' + 1)) (typeFormIncl d p (q' + 1) w)) =
              altFormToFiber d l βs := by simpa only [constSmoothForm_apply] using hst_w
          rw [hst_w', altFormOfFiber_altFormToFiber]
        have hdir (r : Fin (2 * d)) : localDelBarAdjDirOp hσ p q' x r =
            -((altToTypeCLM d p q').comp ((hodgeStarOp hσ hlk x).comp
              ((delDirOp d l r).comp ((hodgeStarOp hσ hkl x).comp
                (typeToAltCLM d p (q' + 1)))))) := by
          change (if h : p ≤ d ∧ q' + 1 ≤ d then _ else 0) = _
          split_ifs with h
          · rfl
          · exact absurd ⟨hbd.1, hq'1⟩ h
        have hpull_sum : delBarAdjSymbol hσ p q' x ξ w =
            -(altToTypeCLM d p q' (hodgeStarOp hσ hlk x (altFormToFiber d (l + 1) γ))) := by
          rw [harg, map_sum, map_sum, ← Finset.sum_neg_distrib]
          simp only [delBarAdjSymbol, hdir, FunLike.coe_sum, Finset.sum_apply, smul_apply,
            _root_.neg_apply, ContinuousLinearMap.comp_apply, map_smul, smul_neg]
        have hst' : hodgeStarOp hσ hlk x (altFormToFiber d (l + 1) γ) =
            altFormToFiber d (p + q') res := by simpa only [constSmoothForm_apply] using hst
        rw [hpull_sum, hst', altToTypeCLM_apply, altFormOfFiber_altFormToFiber, ← map_neg]
      rw [hproj, typeFormIncl_typeFormProj hraw_ty]; exact hraw
    have hcar_zero (β : (Fin d → ℂ) [⋀^Fin (p + 0)]→L[ℝ] ℂ)
        (hβ : β.IsOfType (complexJ0 d) p 0) :
        (-2 : ℂ) • ∑ a : Fin d, conj (c a) • intDzBar a (wedgeOne (xiForm01 d η) β) =
          -(((1 / 2 : ℝ) * ∑ r : Fin (2 * d), (η r) ^ 2 : ℝ) : ℂ) • β := by
      rw [← hc_sq, show xiForm01 d η = ∑ a : Fin d, c a • dzBarForm d a from rfl, wedgeOne_sum_left]
      simp_rw [wedgeOne_smul_left, ← extDzBar_apply, map_sum, map_smul]
      have hdiag (a b : Fin d) : intDzBar a (extDzBar b β) = if a = b then β else 0 := by
        cases p with
        | zero => exact intDzBar_extDzBar_zero a b β
        | succ p' =>
          have h1 := intDzBar_extDzBar_add_extDzBar_intDzBar a b β
          rw [intDzBar_eq_zero_of_type_zero a hβ, map_zero, add_zero] at h1; exact h1
      simp_rw [hdiag]
      ext v
      simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, Finset.mul_sum, Finset.sum_mul, neg_mul]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]; simp; ring
    have hcar_succ {q' : ℕ} (β : (Fin d → ℂ) [⋀^Fin (p + (q' + 1))]→L[ℝ] ℂ) :
        wedgeOne (xiForm01 d η) ((-2 : ℂ) • ∑ a : Fin d, conj (c a) • intDzBar a β) +
          (-2 : ℂ) • ∑ a : Fin d, conj (c a) • intDzBar a (wedgeOne (xiForm01 d η) β) =
          -(((1 / 2 : ℝ) * ∑ r : Fin (2 * d), (η r) ^ 2 : ℝ) : ℂ) • β := by
      rw [← hc_sq, show xiForm01 d η = ∑ a : Fin d, c a • dzBarForm d a from rfl]
      ext v
      rw [ContinuousAlternatingMap.add_apply]
      simp_rw [wedgeOne_sum_left, wedgeOne_smul_left, ← extDzBar_apply, map_smul, map_sum, map_smul]
      simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, Finset.mul_sum, Finset.sum_mul, neg_mul]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      have hterm (b : Fin d) :
          c b * -(2 * (conj (c a) * extDzBar b (intDzBar a β) v)) +
            -(2 * (conj (c a) * (c b * intDzBar a (extDzBar b β) v))) =
          -(2 * (conj (c a) * c b) * (if a = b then β v else 0)) := by
        have hc := congrArg (fun A : (Fin d → ℂ) [⋀^Fin (p + (q' + 1))]→L[ℝ] ℂ ↦ A v)
          (intDzBar_extDzBar_add_extDzBar_intDzBar a b β)
        simp only [ContinuousAlternatingMap.add_apply] at hc
        split_ifs with hab
        · subst hab; simp only [↓reduceIte] at hc; linear_combination -2 * conj (c a) * c a * hc
        · simp only [hab, ↓reduceIte] at hc
          change _ = (0 : ℂ) at hc; change _ = -(2 * _ * 0)
          linear_combination -2 * conj (c a) * c b * hc
      simp_rw [hterm]
      rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]; simp
    refine ContinuousLinearMap.ext fun w ↦ typeFormIncl_injective d p q ?_
    have hM_inj : Function.Injective (fun α : (Fin d → ℂ) [⋀^Fin (p + q)]→L[ℝ] ℂ ↦
        α.compContinuousLinearMap MR) := fun α₁ α₂ h ↦ by
      ext u
      have hu := congrArg (fun A : (Fin d → ℂ) [⋀^Fin (p + q)]→L[ℝ] ℂ ↦
        A (fun i ↦ M.symm (u i))) h
      simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply, MR,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
        Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using hu
    apply hM_inj; dsimp only
    rw [smul_apply, ContinuousLinearMap.id_apply, typeFormIncl_smul, comp_smul_alt]
    cases q with
    | zero =>
      have hlead (j k : Fin (2 * d)) : laplacianLeadOp hσ p 0 x j k =
          (localDelBarAdjDirOp hσ p 0 x j).comp (delBarTypeDirOp d p 0 k) := rfl
      have hquad_op : (∑ j : Fin (2 * d), ∑ k : Fin (2 * d),
            ((ξ j * ξ k : ℝ) : ℂ) • laplacianLeadOp hσ p 0 x j k) w =
          delBarAdjSymbol hσ p 0 x ξ (delBarSymbol d p 0 ξ w) := by
        simp only [hlead, delBarAdjSymbol, delBarSymbol, FunLike.coe_sum,
          Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply, map_sum, map_smul,
          Finset.smul_sum, smul_smul, Complex.ofReal_mul]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          rw [mul_comm]
      rw [hquad_op]
      by_cases h1d : 1 ≤ d
      · rw [hT_adj h1d (delBarSymbol d p 0 ξ w), typeFormIncl_delBarSymbol, comp_wedgeOne,
          hxi01_pull, hcar_zero _ (comp_complexLinear_isOfType M.toContinuousLinearMap
            (typeFormIncl_isOfType d p 0 w)), hη_sq]
      · have hd0 : d = 0 := by omega
        subst hd0
        have h0 : delBarAdjSymbol hσ p 0 x ξ (delBarSymbol 0 p 0 ξ w) = 0 := by
          simp only [delBarAdjSymbol, FunLike.coe_sum, Finset.sum_apply]
          exact Finset.sum_eq_zero fun r _ ↦ Fin.elim0 r
        simp [h0, comp_zero_alt]
    | succ q' =>
      have hlead (j k : Fin (2 * d)) : laplacianLeadOp hσ p (q' + 1) x j k =
          (delBarTypeDirOp d p q' j).comp (localDelBarAdjDirOp hσ p q' x k) +
          (localDelBarAdjDirOp hσ p (q' + 1) x j).comp (delBarTypeDirOp d p (q' + 1) k) := rfl
      have hquad_op : (∑ j : Fin (2 * d), ∑ k : Fin (2 * d),
            ((ξ j * ξ k : ℝ) : ℂ) • laplacianLeadOp hσ p (q' + 1) x j k) w =
          delBarSymbol d p q' ξ (delBarAdjSymbol hσ p q' x ξ w) +
          delBarAdjSymbol hσ p (q' + 1) x ξ (delBarSymbol d p (q' + 1) ξ w) := by
        simp only [hlead, delBarAdjSymbol, delBarSymbol, FunLike.coe_sum,
          Finset.sum_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply, smul_add,
          Finset.sum_add_distrib, map_sum, map_smul, Finset.smul_sum, smul_smul,
          Complex.ofReal_mul]
        congr 1 <;> (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm])
      rw [hquad_op, map_add, comp_add_alt, typeFormIncl_delBarSymbol, comp_wedgeOne, hxi01_pull,
        hT_adj hbd.2 w]
      by_cases hq2 : q' + 2 ≤ d
      · rw [hT_adj hq2 (delBarSymbol d p (q' + 1) ξ w), typeFormIncl_delBarSymbol, comp_wedgeOne,
          hxi01_pull, hcar_succ _, hη_sq]
      · have hdir0 (r : Fin (2 * d)) : localDelBarAdjDirOp hσ p (q' + 1) x r = 0 := by
          change (if h : p ≤ d ∧ q' + 2 ≤ d then _ else 0) = 0
          split_ifs with h
          · exact absurd h.2 hq2
          · rfl
        have hq2_zero : delBarAdjSymbol hσ p (q' + 1) x ξ (delBarSymbol d p (q' + 1) ξ w) = 0 := by
          simp [delBarAdjSymbol, hdir0]
        have hw0 : wedgeOne (xiForm01 d η)
            ((typeFormIncl d p (q' + 1) w).compContinuousLinearMap MR) = 0 := by
          have hty : (wedgeOne (xiForm01 d η)
              ((typeFormIncl d p (q' + 1) w).compContinuousLinearMap MR)).IsOfType
              (complexJ0 d) p (q' + 2) := by
            rw [← hxi01_pull, ← comp_wedgeOne, ← typeFormIncl_delBarSymbol]
            exact comp_complexLinear_isOfType M.toContinuousLinearMap
              (typeFormIncl_isOfType d p _ _)
          exact continuousAlternatingMap_isOfType_eq_zero_of_lt hty (Or.inr (by omega))
        rw [hq2_zero, map_zero, comp_zero_alt, add_zero]
        have hcs := hcar_succ ((typeFormIncl d p (q' + 1) w).compContinuousLinearMap MR)
        rw [hw0, show (-2 : ℂ) • ∑ a : Fin d, conj (c a) • intDzBar a (0 : _ [⋀^Fin _]→L[ℝ] ℂ) = 0
          from by ext v; simp, add_zero] at hcs
        rw [hcs, hη_sq]
  · refine ContinuousLinearMap.ext fun w ↦ ?_
    have hgt : d < p ∨ d < q := by omega
    have hw0 : w = 0 := typeFormIncl_injective d p q
      ((continuousAlternatingMap_isOfType_eq_zero_of_lt (typeFormIncl_isOfType d p q w) hgt).trans
        (map_zero _).symm)
    subst hw0; simp

private lemma sum_quad_single {n : ℕ} {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (F : Fin n → Fin n → V) (r s : Fin n) :
    ∑ a : Fin n, ∑ b : Fin n,
        (((if a = r then (1 : ℝ) else 0) * (if b = s then (1 : ℝ) else 0) : ℝ) : ℂ) • F a b =
      F r s := by
  rw [Finset.sum_eq_single r (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha]) (by simp),
    Finset.sum_eq_single s (fun b _ hb ↦ by simp [hb]) (by simp)]; simp

private lemma sum_quad_add_single {n : ℕ} {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (F : Fin n → Fin n → V) (j k : Fin n) :
    ∑ a : Fin n, ∑ b : Fin n,
        ((((if a = j then (1 : ℝ) else 0) + (if a = k then (1 : ℝ) else 0)) *
          ((if b = j then (1 : ℝ) else 0) + (if b = k then (1 : ℝ) else 0)) : ℝ) : ℂ) • F a b =
      F j j + F j k + F k j + F k k := by
  have hexp (a b : Fin n) :
      ((((if a = j then (1 : ℝ) else 0) + (if a = k then (1 : ℝ) else 0)) *
        ((if b = j then (1 : ℝ) else 0) + (if b = k then (1 : ℝ) else 0)) : ℝ) : ℂ) =
      (((if a = j then (1 : ℝ) else 0) * (if b = j then 1 else 0) : ℝ) : ℂ) +
      (((if a = j then (1 : ℝ) else 0) * (if b = k then 1 else 0) : ℝ) : ℂ) +
      (((if a = k then (1 : ℝ) else 0) * (if b = j then 1 else 0) : ℝ) : ℂ) +
      (((if a = k then (1 : ℝ) else 0) * (if b = k then 1 else 0) : ℝ) : ℂ) := by
    push_cast; ring
  simp_rw [hexp, add_smul, Finset.sum_add_distrib, sum_quad_single]

/-- Symmetrized leading coefficient identity for `localDolbeaultLaplacian`:
`T_{jk}(x) + T_{kj}(x) = -((G(x)⁻¹)_{jk}) • id` on `chartDom U_ℂ`. -/
theorem laplacianLeadOp_symm_eq (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ)
    {x : CoordinateSpace (2 * d)} (hx : x ∈ chartDom U_ℂ) (j k : Fin (2 * d)) :
    laplacianLeadOp hσ p q x j k + laplacianLeadOp hσ p q x k j =
      -(kahlerInvMetricMat hσ x j k : ℂ) • ContinuousLinearMap.id ℂ (TypeFormFiber d p q) := by
  have hpickR (r s : Fin (2 * d)) :
      ∑ a : Fin (2 * d), ∑ b : Fin (2 * d),
        kahlerInvMetricMat hσ x a b * (if a = r then (1 : ℝ) else 0) *
          (if b = s then (1 : ℝ) else 0) = kahlerInvMetricMat hσ x r s := by
    rw [Finset.sum_eq_single r (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha]) (by simp),
      Finset.sum_eq_single s (fun b _ hb ↦ by simp [hb]) (by simp)]; simp
  have hbasis (r : Fin (2 * d)) :
      laplacianLeadOp hσ p q x r r =
        -(((1 / 2 : ℝ) * kahlerInvMetricMat hσ x r r : ℝ) : ℂ) •
          ContinuousLinearMap.id ℂ (TypeFormFiber d p q) := by
    have h := laplacianLeadOp_quad_eq hσ p q hx (coordBasis r)
    simp_rw [coordBasis_apply r] at h
    rw [sum_quad_single (laplacianLeadOp hσ p q x) r r, hpickR r r] at h; exact h
  have hsum := laplacianLeadOp_quad_eq hσ p q hx (coordBasis j + coordBasis k)
  have hcb2 (a : Fin (2 * d)) :
      (coordBasis j + coordBasis k) a = (if a = j then 1 else 0) + (if a = k then 1 else 0) := by
    change coordBasis j a + coordBasis k a = _; rw [coordBasis_apply, coordBasis_apply]
  simp_rw [hcb2] at hsum
  have hR : ∑ a : Fin (2 * d), ∑ b : Fin (2 * d), kahlerInvMetricMat hσ x a b *
      ((if a = j then (1 : ℝ) else 0) + (if a = k then (1 : ℝ) else 0)) *
      ((if b = j then (1 : ℝ) else 0) + (if b = k then (1 : ℝ) else 0)) =
      kahlerInvMetricMat hσ x j j + 2 * kahlerInvMetricMat hσ x j k +
        kahlerInvMetricMat hσ x k k := by
    have hsym : kahlerInvMetricMat hσ x k j = kahlerInvMetricMat hσ x j k := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (kahlerInvMetricMat_symm hσ hx) j) k
    have hexp (a b : Fin (2 * d)) : kahlerInvMetricMat hσ x a b *
        ((if a = j then (1 : ℝ) else 0) + (if a = k then (1 : ℝ) else 0)) *
        ((if b = j then (1 : ℝ) else 0) + (if b = k then (1 : ℝ) else 0)) =
      kahlerInvMetricMat hσ x a b * (if a = j then 1 else 0) * (if b = j then 1 else 0) +
      kahlerInvMetricMat hσ x a b * (if a = j then 1 else 0) * (if b = k then 1 else 0) +
      kahlerInvMetricMat hσ x a b * (if a = k then 1 else 0) * (if b = j then 1 else 0) +
      kahlerInvMetricMat hσ x a b * (if a = k then 1 else 0) * (if b = k then 1 else 0) := by ring
    simp_rw [hexp, Finset.sum_add_distrib, hpickR, hsym]; ring
  rw [sum_quad_add_single (laplacianLeadOp hσ p q x) j k, hR, hbasis j, hbasis k] at hsum
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have hw := congrArg (fun L : TypeFormFiber d p q →L[ℂ] TypeFormFiber d p q ↦ L w) hsum
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply] at hw ⊢
  let cjj : ℂ := ((1 / 2 : ℝ) * kahlerInvMetricMat hσ x j j : ℝ)
  let ckk : ℂ := ((1 / 2 : ℝ) * kahlerInvMetricMat hσ x k k : ℝ)
  have hsub : (laplacianLeadOp hσ p q x j k) w + (laplacianLeadOp hσ p q x k j) w =
      ((-cjj) • w + (laplacianLeadOp hσ p q x j k) w + (laplacianLeadOp hσ p q x k j) w +
        (-ckk) • w) + (cjj • w + ckk • w) := by simp only [neg_smul]; abel
  rw [hsub, hw, ← add_smul, ← add_smul]
  change _ = (-(kahlerInvMetricMat hσ x j k : ℂ)) • w
  congr 1; simp only [cjj, ckk]; push_cast; ring

end PrincipalSymbol

/-! ### 2. Main theorem: `localDolbeaultLaplacian` as an elliptic `secondOrderDiffOp` -/

section MainTheorem

variable {d : ℕ} {U_ℂ : Opens (Fin d → ℂ)} {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) U_ℂ}

/-- Scalar principal symbol matrix `A_{jk}(x) = (1 / 2) * (G(x)⁻¹)_{jk}` of
`localDolbeaultLaplacian` on `chartDom U_ℂ`. -/
def laplacianPrincipal (hσ : σ.IsKahler (Fin d → ℂ)) (x : CoordinateSpace (2 * d))
    (j k : Fin (2 * d)) : ℝ :=
  (1 / 2 : ℝ) * kahlerInvMetricMat hσ x j k

/-- Pointwise evaluation of `laplacianPrincipal`. -/
@[simp] theorem laplacianPrincipal_apply (hσ : σ.IsKahler (Fin d → ℂ))
    (x : CoordinateSpace (2 * d)) (j k : Fin (2 * d)) :
    laplacianPrincipal hσ x j k = (1 / 2 : ℝ) * kahlerInvMetricMat hσ x j k := rfl

/-- `laplacianPrincipal` is `C^∞` on `chartDom U_ℂ`. -/
theorem contDiffOn_laplacianPrincipal (hσ : σ.IsKahler (Fin d → ℂ)) (j k : Fin (2 * d)) :
    ContDiffOn ℝ ∞ (fun x ↦ laplacianPrincipal hσ x j k) (chartDom U_ℂ) :=
  contDiffOn_const.mul (contDiffOn_kahlerInvMetricMat_entry hσ j k)

/-- `laplacianPrincipal` is symmetric in `(j, k)` on `chartDom U_ℂ`. -/
theorem laplacianPrincipal_symm (hσ : σ.IsKahler (Fin d → ℂ)) {x : CoordinateSpace (2 * d)}
    (hx : x ∈ chartDom U_ℂ) (j k : Fin (2 * d)) :
    laplacianPrincipal hσ x j k = laplacianPrincipal hσ x k j := by
  have h := congrFun (congrFun (kahlerInvMetricMat_symm hσ hx) k) j
  simp only [Matrix.transpose_apply] at h; simp only [laplacianPrincipal, h]

/-- Strict ellipticity of `laplacianPrincipal` on `chartDom U_ℂ`. -/
theorem laplacianPrincipal_pos (hσ : σ.IsKahler (Fin d → ℂ)) {x : CoordinateSpace (2 * d)}
    (hx : x ∈ chartDom U_ℂ) {ξ : CoordinateSpace (2 * d)} (hξ : ξ ≠ 0) :
    0 < ∑ j : Fin (2 * d), ∑ k : Fin (2 * d), laplacianPrincipal hσ x j k * ξ j * ξ k := by
  have hpos := kahlerInvMetricMat_pos hσ hx hξ
  have heq : ∑ j : Fin (2 * d), ∑ k : Fin (2 * d), laplacianPrincipal hσ x j k * ξ j * ξ k =
      (1 / 2 : ℝ) * ∑ j : Fin (2 * d), ∑ k : Fin (2 * d),
        kahlerInvMetricMat hσ x j k * ξ j * ξ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [laplacianPrincipal]; ring
  rw [heq]; positivity

/-- **Main theorem**: on `chartDom U_ℂ`, `localDolbeaultLaplacian hσ hw_sm hw_pos p q` acts on
smooth `(p, q)`-forms as `secondOrderDiffOp (laplacianPrincipal hσ) (laplacianFirstOp hσ w p q)
(laplacianZeroOp hσ w p q)`. -/
theorem localDolbeaultLaplacian_eq_secondOrderDiffOp (hσ : σ.IsKahler (Fin d → ℂ)) {w : U_ℂ → ℝ}
    (hw_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ w) (hw_pos : ∀ y, 0 < w y) (p q : ℕ)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ (p + q))
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) U_ℂ) p q)
    {x : CoordinateSpace (2 * d)} (hx : x ∈ chartDom U_ℂ) :
    typeFormProj d p q
        ((localDolbeaultLaplacian hσ hw_sm hw_pos p q φ).1 ⟨coordToComplex d x, hx⟩) =
      secondOrderDiffOp (laplacianPrincipal hσ)
        (laplacianFirstOp hσ w p q) (laplacianZeroOp hσ w p q)
        (fun y ↦ typeFormProj d p q (formCoordFun φ y)) x := by
  let u := fun y ↦ typeFormProj d p q (formCoordFun φ y)
  have hu_cd : ContDiffOn ℝ ∞ u (chartDom U_ℂ) :=
    (typeFormProj d p q).contDiff.comp_contDiffOn (contDiffOn_formCoordFun φ)
  have hraw := typeFormProj_localDolbeaultLaplacian_raw hσ hw_sm hw_pos p q φ hφ hx
  rw [formCoordFun_of_mem _ hx] at hraw
  change _ = -∑ j : Fin (2 * d), ∑ k : Fin (2 * d), laplacianPrincipal hσ x j k •
        lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y (coordBasis k)) x (coordBasis j) +
      ∑ j : Fin (2 * d), laplacianFirstOp hσ w p q x j (lineDeriv ℝ u x (coordBasis j)) +
      laplacianZeroOp hσ w p q x (u x)
  rw [hraw]; congr 2
  let H (j k : Fin (2 * d)) : TypeFormFiber d p q :=
    lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y (coordBasis k)) x (coordBasis j)
  have hsym (j k : Fin (2 * d)) : H j k = H k j :=
    lineDeriv_comm_of_contDiffOn (isOpen_chartDom U_ℂ) hu_cd hx (coordBasis j) (coordBasis k)
  have h2 : (2 : ℂ) • ∑ j : Fin (2 * d), ∑ k : Fin (2 * d),
        laplacianLeadOp hσ p q x j k (H j k) =
      (2 : ℂ) • (-∑ j : Fin (2 * d), ∑ k : Fin (2 * d), laplacianPrincipal hσ x j k • H j k) := by
    have hL : (2 : ℂ) • ∑ j : Fin (2 * d), ∑ k : Fin (2 * d),
          laplacianLeadOp hσ p q x j k (H j k) =
        ∑ j : Fin (2 * d), ∑ k : Fin (2 * d),
          (laplacianLeadOp hσ p q x j k + laplacianLeadOp hσ p q x k j) (H j k) := by
      rw [two_smul]; conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hsym k j]; rfl
    rw [hL, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [laplacianLeadOp_symm_eq hσ p q hx j k, smul_apply, ContinuousLinearMap.id_apply,
      neg_smul, ← algebraMap_smul ℂ (laplacianPrincipal hσ x j k) (H j k), smul_smul]
    congr 2; change (kahlerInvMetricMat hσ x j k : ℂ) = (2 : ℂ) * (laplacianPrincipal hσ x j k : ℂ)
    simp only [laplacianPrincipal, Complex.ofReal_mul]; push_cast; ring
  exact smul_right_injective (TypeFormFiber d p q) (two_ne_zero : (2 : ℂ) ≠ 0) h2

/-- Shifted twisted Dolbeault Laplacian `(Δ_{∂̄, w} + id)` as an elliptic `secondOrderDiffOp` on
`chartDom U_ℂ`. -/
theorem localDolbeaultLaplacian_add_id_eq_secondOrderDiffOp (hσ : σ.IsKahler (Fin d → ℂ))
    {w : U_ℂ → ℝ} (hw_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ w) (hw_pos : ∀ y, 0 < w y) (p q : ℕ)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ (p + q))
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) U_ℂ) p q)
    {x : CoordinateSpace (2 * d)} (hx : x ∈ chartDom U_ℂ) :
    typeFormProj d p q
        ((localDolbeaultLaplacian hσ hw_sm hw_pos p q φ + φ).1 ⟨coordToComplex d x, hx⟩) =
      secondOrderDiffOp (laplacianPrincipal hσ) (laplacianFirstOp hσ w p q)
        (fun y ↦ laplacianZeroOp hσ w p q y + ContinuousLinearMap.id ℂ (TypeFormFiber d p q))
        (fun y ↦ typeFormProj d p q (formCoordFun φ y)) x := by
  let a : (Fin d → ℂ) [⋀^Fin (p + q)]→L[ℝ] ℂ :=
    (localDolbeaultLaplacian hσ hw_sm hw_pos p q φ).1 ⟨coordToComplex d x, hx⟩
  let b : (Fin d → ℂ) [⋀^Fin (p + q)]→L[ℝ] ℂ := φ.1 ⟨coordToComplex d x, hx⟩
  change typeFormProj d p q (a + b) = _
  rw [map_add, show typeFormProj d p q a = secondOrderDiffOp (laplacianPrincipal hσ)
      (laplacianFirstOp hσ w p q) (laplacianZeroOp hσ w p q)
      (fun y ↦ typeFormProj d p q (formCoordFun φ y)) x from
      localDolbeaultLaplacian_eq_secondOrderDiffOp hσ hw_sm hw_pos p q φ hφ hx,
    show b = formCoordFun φ x from (formCoordFun_of_mem φ hx).symm]
  exact add_assoc _ _ _

end MainTheorem

end AlgebraicGeometry.Kollar
