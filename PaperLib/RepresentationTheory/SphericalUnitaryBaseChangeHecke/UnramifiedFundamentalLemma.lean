module

public import PaperLib.Geometry.Building.UnitaryTree
public import PaperLib.RepresentationTheory.SphericalUnitaryBaseChangeHecke.QuadraticNormCount

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unramified Endoscopic Fundamental Lemma for `U(1) × U(1) → U(1, 1)`

Classifies all self-dual and `ϖ`-modular full-rank lattices in the Bruhat–Tits tree of `U(1, 1)`
via lower-triangular Hermite normal form, characterizes fixed lattices of diagonal unitary elements
`γ = diag(γ₁, γ₂)`, proves the exact alternating telescoping identity, and establishes the
unconditional unit and full spherical Hecke endoscopic fundamental lemmas under standard Lean
axioms.
-/

public section

open Matrix

namespace UnitaryEndoscopy

/-! ## Part B.2 & B.3: `U(1, 1)` Bruhat–Tits Tree Lattices and Unramified Fundamental Lemma -/

section U11FundamentalLemma

open scoped UnitaryEndoscopy.UnramifiedQuadraticDVR

namespace UnramifiedQuadraticDVR

/-- The Galois involution `σ` on `D.quadField`. -/
def quadSigma (D : UnramifiedQuadraticDVR) : D.quadField →+* D.quadField :=
  (QuadraticAlgebra.starAlgEquiv : D.quadField ≃ₐ[FractionRing D.A] D.quadField).toRingHom

theorem quadSigma_involutive (D : UnramifiedQuadraticDVR) : Function.Involutive D.quadSigma :=
  fun z ↦ star_star z

theorem quadSigma_int (D : UnramifiedQuadraticDVR) (a : D.quadRing) :
    D.quadSigma (algebraMap D.quadRing D.quadField a) ∈
      Set.range (algebraMap D.quadRing D.quadField) :=
  ⟨star a, QuadraticAlgebra.ext (by simp [quadSigma]) (by simp [quadSigma])⟩

@[simp] theorem quadSigma_algebraMap (D : UnramifiedQuadraticDVR) (a : D.quadRing) :
    D.quadSigma (algebraMap D.quadRing D.quadField a) =
      algebraMap D.quadRing D.quadField (star a) :=
  QuadraticAlgebra.ext (by simp [quadSigma]) (by simp [quadSigma])

theorem star_ϖQuad (D : UnramifiedQuadraticDVR) : star D.ϖQuad = D.ϖQuad :=
  QuadraticAlgebra.ext (by simp [D.ϖQuad_def]) (by simp [D.ϖQuad_def])

theorem quadSigma_ϖUnit (D : UnramifiedQuadraticDVR) :
    D.quadSigma (D.ϖUnit : D.quadField) = (D.ϖUnit : D.quadField) := by
  rw [coe_ϖUnit, quadSigma_algebraMap, D.star_ϖQuad]

/-- The diagonal split Hermitian form `H = diag(1, -1)` for `U(1, 1)` over `D.quadField`. -/
def u11Form (D : UnramifiedQuadraticDVR) : Matrix (Fin 2) (Fin 2) D.quadField :=
  Matrix.diagonal ![1, -1]

theorem u11Form_def (D : UnramifiedQuadraticDVR) :
    D.u11Form = Matrix.diagonal ![1, -1] := by rfl

theorem u11Form_det_isUnit (D : UnramifiedQuadraticDVR) : IsUnit D.u11Form.det := by
  simp [u11Form]

theorem u11Form_herm (D : UnramifiedQuadraticDVR) :
    (D.u11Form.map D.quadSigma)ᵀ = D.u11Form :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [u11Form]

/-- Hermitian dual of a full-rank `D.quadRing`-lattice in `D.quadField²` for `U(1, 1)`. -/
noncomputable def dualLat (D : UnramifiedQuadraticDVR)
    (L : BruhatTits.FullRankLattice D.quadRing D.quadField 2) :
    BruhatTits.FullRankLattice D.quadRing D.quadField 2 :=
  BruhatTits.dualLattice D.quadSigma_int D.u11Form_det_isUnit L

theorem dualLat_def (D : UnramifiedQuadraticDVR)
    (L : BruhatTits.FullRankLattice D.quadRing D.quadField 2) :
    D.dualLat L = BruhatTits.dualLattice D.quadSigma_int D.u11Form_det_isUnit L := by rfl

/-- Self-duality predicate `L♯ = L` for `U(1, 1)`. -/
def IsSelfDualLat (D : UnramifiedQuadraticDVR)
    (L : BruhatTits.FullRankLattice D.quadRing D.quadField 2) : Prop :=
  D.dualLat L = L

/-- `ϖ`-modularity predicate `L♯ = ϖ⁻¹ • L` for `U(1, 1)`. -/
def IsPiModularLat (D : UnramifiedQuadraticDVR)
    (L : BruhatTits.FullRankLattice D.quadRing D.quadField 2) : Prop :=
  D.dualLat L = GeneralLinearGroup.scalar (Fin 2) D.ϖUnit⁻¹ • L

theorem det_map_quad (D : UnramifiedQuadraticDVR) (A : Matrix (Fin 2) (Fin 2) D.quadRing) :
    (A.map (algebraMap D.quadRing D.quadField)).det = algebraMap D.quadRing D.quadField A.det := by
  simp [Matrix.det_fin_two]

theorem mem_stabilizer_of_entries_det_unit (D : UnramifiedQuadraticDVR)
    {M : GL (Fin 2) D.quadField}
    (hent : ∀ i j, M.1 i j ∈ Set.range (algebraMap D.quadRing D.quadField))
    (hdet : ∃ u : D.quadRingˣ, M.1.det = algebraMap D.quadRing D.quadField u) :
    M ∈ MulAction.stabilizer (GL (Fin 2) D.quadField)
      (BruhatTits.stdLattice D.quadRing D.quadField 2) := by
  rcases hdet with ⟨u, hu⟩
  let A : Matrix (Fin 2) (Fin 2) D.quadRing := Matrix.of fun i j ↦ (hent i j).choose
  have hAM : A.map (algebraMap D.quadRing D.quadField) = M.1 :=
    Matrix.ext fun i j ↦ (hent i j).choose_spec
  have hAdet : A.det = u := D.algebraMap_quad_injective (by rw [← D.det_map_quad, hAM, hu])
  let Binv : Matrix (Fin 2) (Fin 2) D.quadRing := ((u⁻¹ : D.quadRingˣ) : D.quadRing) • A.adjugate
  have hAB : A * Binv = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, hAdet, smul_smul, Units.inv_mul, one_smul]
  have hMinv : (M⁻¹ : GL (Fin 2) D.quadField).1 = Binv.map (algebraMap D.quadRing D.quadField) := by
    have hmul : M.1 * Binv.map (algebraMap D.quadRing D.quadField) = 1 := by
      rw [← hAM, ← Matrix.map_mul, hAB, Matrix.map_one _ (map_zero _) (map_one _)]
    have hinvM : (M⁻¹ : GL (Fin 2) D.quadField).1 * M.1 = 1 := by
      rw [← GeneralLinearGroup.coe_mul, inv_mul_cancel]; rfl
    rw [← Matrix.mul_one (M⁻¹ : GL (Fin 2) D.quadField).1, ← hmul, ← Matrix.mul_assoc, hinvM,
      Matrix.one_mul]
  rw [BruhatTits.mem_stabilizer_stdLattice_iff]
  exact ⟨hent, fun i j ↦ ⟨Binv i j, by rw [hMinv]; rfl⟩⟩

theorem det_unit_of_mem_stabilizer (D : UnramifiedQuadraticDVR)
    {M : GL (Fin 2) D.quadField}
    (hM : M ∈ MulAction.stabilizer (GL (Fin 2) D.quadField)
      (BruhatTits.stdLattice D.quadRing D.quadField 2)) :
    ∃ u : D.quadRingˣ, M.1.det = algebraMap D.quadRing D.quadField u := by
  rw [BruhatTits.mem_stabilizer_stdLattice_iff] at hM
  let A : Matrix (Fin 2) (Fin 2) D.quadRing := Matrix.of fun i j ↦ (hM.1 i j).choose
  let B : Matrix (Fin 2) (Fin 2) D.quadRing := Matrix.of fun i j ↦ (hM.2 i j).choose
  have hAM : A.map (algebraMap D.quadRing D.quadField) = M.1 :=
    Matrix.ext fun i j ↦ (hM.1 i j).choose_spec
  have hBM : B.map (algebraMap D.quadRing D.quadField) = (M⁻¹ : GL (Fin 2) D.quadField).1 :=
    Matrix.ext fun i j ↦ (hM.2 i j).choose_spec
  have hAB : A.det * B.det = 1 := D.algebraMap_quad_injective (by
    rw [map_mul, map_one, ← D.det_map_quad, ← D.det_map_quad, hAM, hBM, ← Matrix.det_mul,
      ← GeneralLinearGroup.coe_mul, mul_inv_cancel]; exact Matrix.det_one)
  exact ⟨(isUnit_iff_exists_inv.mpr ⟨B.det, hAB⟩).unit, by rw [← hAM, D.det_map_quad]; rfl⟩

/-- Lower-triangular matrix `![![ϖ^r, 0], ![c, ϖ^s]]` in `GL (Fin 2) D.quadField`. -/
noncomputable def lowerTriGL (D : UnramifiedQuadraticDVR) (r s : ℤ) (c : D.quadField) :
    GL (Fin 2) D.quadField where
  val := Matrix.of ![![(D.ϖUnit : D.quadField) ^ r, 0], ![c, (D.ϖUnit : D.quadField) ^ s]]
  inv := Matrix.of ![![(D.ϖUnit : D.quadField) ^ (-r), 0],
    ![-((D.ϖUnit : D.quadField) ^ (-r - s) * c), (D.ϖUnit : D.quadField) ^ (-s)]]
  val_inv := Matrix.ext fun i j ↦ by
    have hϖ := D.ϖUnit.ne_zero
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, -coe_ϖUnit, mul_inv_cancel₀ (zpow_ne_zero _ hϖ)]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        one_ne_zero, ↓reduceIte, mul_neg]
      rw [show (D.ϖUnit : D.quadField) ^ s * ((D.ϖUnit : D.quadField) ^ (-r - s) * c) =
        (D.ϖUnit : D.quadField) ^ (-r) * c by
        rw [← mul_assoc, ← zpow_add₀ hϖ, show s + (-r - s) = -r by ring]]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, -coe_ϖUnit, mul_inv_cancel₀ (zpow_ne_zero _ hϖ)]
  inv_val := Matrix.ext fun i j ↦ by
    have hϖ := D.ϖUnit.ne_zero
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, -coe_ϖUnit, inv_mul_cancel₀ (zpow_ne_zero _ hϖ)]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        one_ne_zero, ↓reduceIte, neg_mul]
      rw [show (D.ϖUnit : D.quadField) ^ (-r - s) * c * (D.ϖUnit : D.quadField) ^ r =
        (D.ϖUnit : D.quadField) ^ (-s) * c by
        rw [mul_right_comm, ← zpow_add₀ hϖ, show -r - s + r = -s by ring]]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, -coe_ϖUnit, inv_mul_cancel₀ (zpow_ne_zero _ hϖ)]

theorem coe_lowerTriGL (D : UnramifiedQuadraticDVR) (r s : ℤ) (c : D.quadField) :
    (D.lowerTriGL r s c).1 =
      Matrix.of ![![(D.ϖUnit : D.quadField) ^ r, 0], ![c, (D.ϖUnit : D.quadField) ^ s]] := by rfl

theorem coe_inv_lowerTriGL (D : UnramifiedQuadraticDVR) (r s : ℤ) (c : D.quadField) :
    ((D.lowerTriGL r s c)⁻¹ : GL (Fin 2) D.quadField).1 =
      Matrix.of ![![(D.ϖUnit : D.quadField) ^ (-r), 0],
        ![-((D.ϖUnit : D.quadField) ^ (-r - s) * c), (D.ϖUnit : D.quadField) ^ (-s)]] := by rfl

private theorem coe_inv_mul_lowerTriGL (D : UnramifiedQuadraticDVR) (r₁ s₁ r₂ s₂ : ℤ)
    (c₁ c₂ : D.quadField) :
    ((D.lowerTriGL r₁ s₁ c₁)⁻¹ * D.lowerTriGL r₂ s₂ c₂).1 =
      Matrix.of ![![(D.ϖUnit : D.quadField) ^ (r₂ - r₁), 0],
        ![(D.ϖUnit : D.quadField) ^ (-s₁) * (c₂ - (D.ϖUnit : D.quadField) ^ (r₂ - r₁) * c₁),
          (D.ϖUnit : D.quadField) ^ (s₂ - s₁)]] := by
  have hϖ := D.ϖUnit.ne_zero
  refine Matrix.ext fun i j ↦ ?_
  rw [GeneralLinearGroup.coe_mul, coe_inv_lowerTriGL, coe_lowerTriGL]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, mul_zero, zero_mul, add_zero,
      zero_add]
  · rw [← zpow_add₀ hϖ, neg_add_eq_sub]
  · rw [show -((D.ϖUnit : D.quadField) ^ (-r₁ - s₁) * c₁) * (D.ϖUnit : D.quadField) ^ r₂ =
      -((D.ϖUnit : D.quadField) ^ (-s₁) * ((D.ϖUnit : D.quadField) ^ (r₂ - r₁) * c₁)) by
      rw [neg_mul, mul_right_comm, ← zpow_add₀ hϖ, ← mul_assoc, ← zpow_add₀ hϖ,
        show -r₁ - s₁ + r₂ = -s₁ + (r₂ - r₁) by ring]]; ring
  · rw [← zpow_add₀ hϖ, neg_add_eq_sub]

theorem lowerTriGL_smul_eq_iff (D : UnramifiedQuadraticDVR) (r₁ s₁ r₂ s₂ : ℤ)
    (c₁ c₂ : D.quadField) :
    D.lowerTriGL r₁ s₁ c₁ • BruhatTits.stdLattice D.quadRing D.quadField 2 =
      D.lowerTriGL r₂ s₂ c₂ • BruhatTits.stdLattice D.quadRing D.quadField 2 ↔
      r₁ = r₂ ∧ s₁ = s₂ ∧
        (D.ϖUnit : D.quadField) ^ (-s₁) * (c₂ - c₁) ∈
          Set.range (algebraMap D.quadRing D.quadField) := by
  rw [show (D.lowerTriGL r₁ s₁ c₁ • BruhatTits.stdLattice D.quadRing D.quadField 2 =
      D.lowerTriGL r₂ s₂ c₂ • BruhatTits.stdLattice D.quadRing D.quadField 2) ↔
      (D.lowerTriGL r₁ s₁ c₁)⁻¹ * D.lowerTriGL r₂ s₂ c₂ ∈
        MulAction.stabilizer (GL (Fin 2) D.quadField)
          (BruhatTits.stdLattice D.quadRing D.quadField 2) by
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]]
  have hP := D.coe_inv_mul_lowerTriGL r₁ s₁ r₂ s₂ c₁ c₂
  have hPi : (((D.lowerTriGL r₁ s₁ c₁)⁻¹ * D.lowerTriGL r₂ s₂ c₂)⁻¹ : GL (Fin 2) D.quadField).1 =
      ((D.lowerTriGL r₂ s₂ c₂)⁻¹ * D.lowerTriGL r₁ s₁ c₁).1 := by rw [_root_.mul_inv_rev, inv_inv]
  constructor
  · intro hmem; rw [BruhatTits.mem_stabilizer_stdLattice_iff] at hmem
    have hr1 : 0 ≤ r₂ - r₁ := (D.zpow_ϖUnit_mem_range_iff _).mp (by simpa [hP] using hmem.1 0 0)
    have hr2 : 0 ≤ r₁ - r₂ := (D.zpow_ϖUnit_mem_range_iff _).mp (by
      simpa [hPi, D.coe_inv_mul_lowerTriGL] using hmem.2 0 0)
    have hs1 : 0 ≤ s₂ - s₁ := (D.zpow_ϖUnit_mem_range_iff _).mp (by simpa [hP] using hmem.1 1 1)
    have hs2 : 0 ≤ s₁ - s₂ := (D.zpow_ϖUnit_mem_range_iff _).mp (by
      simpa [hPi, D.coe_inv_mul_lowerTriGL] using hmem.2 1 1)
    have hr : r₁ = r₂ := by omega
    have hs : s₁ = s₂ := by omega
    refine ⟨hr, hs, ?_⟩; subst hr hs; simpa [hP] using hmem.1 1 0
  · rintro ⟨rfl, rfl, hc⟩
    refine D.mem_stabilizer_of_entries_det_unit (fun i j ↦ ?_)
      ⟨1, by rw [hP, Matrix.det_fin_two]; simp⟩
    rw [hP]; fin_cases i <;> fin_cases j
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · simpa using hc
    · exact ⟨1, by simp⟩

/-- Lower-triangular Hermite normal form: every full-rank `D.quadRing`-lattice in `D.quadField²`
is of the form `lowerTriGL D r s c • stdLattice`. -/
theorem exists_lowerTriGL_smul_stdLattice (D : UnramifiedQuadraticDVR)
    (L : BruhatTits.FullRankLattice D.quadRing D.quadField 2) :
    ∃ (r s : ℤ) (c : D.quadField),
      D.lowerTriGL r s c • BruhatTits.stdLattice D.quadRing D.quadField 2 = L := by
  have hϖ := D.ϖUnit.ne_zero
  obtain ⟨g, rfl⟩ := BruhatTits.exists_smul_stdLattice L
  let swapGL : GL (Fin 2) D.quadField :=
    ⟨Matrix.of ![![0, 1], ![1, 0]], Matrix.of ![![0, 1], ![1, 0]],
      Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hswap : swapGL ∈ MulAction.stabilizer (GL (Fin 2) D.quadField)
      (BruhatTits.stdLattice D.quadRing D.quadField 2) :=
    D.mem_stabilizer_of_entries_det_unit
      (fun i j ↦ by fin_cases i <;> fin_cases j <;>
        first | exact ⟨0, map_zero _⟩ | exact ⟨1, map_one _⟩)
      ⟨-1, by simp [swapGL, Matrix.det_fin_two]⟩
  let shearGL (t : D.quadRing) : GL (Fin 2) D.quadField :=
    ⟨Matrix.of ![![1, algebraMap D.quadRing D.quadField t], ![0, 1]],
     Matrix.of ![![1, -(algebraMap D.quadRing D.quadField t)], ![0, 1]],
     Matrix.ext fun i j ↦ by
       fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
     Matrix.ext fun i j ↦ by
       fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hshear : ∀ t, shearGL t ∈ MulAction.stabilizer (GL (Fin 2) D.quadField)
      (BruhatTits.stdLattice D.quadRing D.quadField 2) := fun t ↦
    D.mem_stabilizer_of_entries_det_unit
      (fun i j ↦ by fin_cases i <;> fin_cases j <;>
        first | exact ⟨0, map_zero _⟩ | exact ⟨1, map_one _⟩ | exact ⟨t, rfl⟩)
      ⟨1, by simp [shearGL, Matrix.det_fin_two]⟩
  have elim_step : ∀ (h : GL (Fin 2) D.quadField) (n₁ n₂ : ℤ) (u₁ u₂ : D.quadRingˣ),
      n₁ ≤ n₂ → h.1 0 0 = (D.ϖUnit : D.quadField) ^ n₁ * algebraMap D.quadRing D.quadField u₁ →
      h.1 0 1 = (D.ϖUnit : D.quadField) ^ n₂ * algebraMap D.quadRing D.quadField u₂ →
      ∃ t : D.quadRing, (h * shearGL t).1 0 1 = 0 := fun h n₁ n₂ u₁ u₂ hle h1 h2 ↦ by
    let t : D.quadRing := -(D.ϖQuad ^ (n₂ - n₁).toNat * ((u₂ * u₁⁻¹ : D.quadRingˣ) : D.quadRing))
    refine ⟨t, ?_⟩
    have hmul : (h * shearGL t).1 0 1 =
        h.1 0 0 * algebraMap D.quadRing D.quadField t + h.1 0 1 := by
      simp [shearGL, Matrix.mul_apply, Fin.sum_univ_two]
    have hu : (u₁ : D.quadRing) * ((u₂ * u₁⁻¹ : D.quadRingˣ) : D.quadRing) = u₂ := by
      rw [← Units.val_mul, mul_comm u₂, mul_inv_cancel_left]
    rw [hmul, h1, h2, show t = -(D.ϖQuad ^ (n₂ - n₁).toNat *
      ((u₂ * u₁⁻¹ : D.quadRingˣ) : D.quadRing)) from rfl,
      map_neg, map_mul, map_pow, ← coe_ϖUnit, ← zpow_natCast,
      Int.toNat_of_nonneg (sub_nonneg.mpr hle), mul_neg,
      show (D.ϖUnit : D.quadField) ^ n₁ * algebraMap D.quadRing D.quadField u₁ *
        ((D.ϖUnit : D.quadField) ^ (n₂ - n₁) *
          algebraMap D.quadRing D.quadField (u₂ * u₁⁻¹ : D.quadRingˣ)) =
        (D.ϖUnit : D.quadField) ^ n₂ * algebraMap D.quadRing D.quadField u₂ by
        rw [show (D.ϖUnit : D.quadField) ^ n₁ * algebraMap D.quadRing D.quadField u₁ *
            ((D.ϖUnit : D.quadField) ^ (n₂ - n₁) *
              algebraMap D.quadRing D.quadField (u₂ * u₁⁻¹ : D.quadRingˣ)) =
            ((D.ϖUnit : D.quadField) ^ n₁ * (D.ϖUnit : D.quadField) ^ (n₂ - n₁)) *
              (algebraMap D.quadRing D.quadField u₁ *
                algebraMap D.quadRing D.quadField (u₂ * u₁⁻¹ : D.quadRingˣ)) by ring,
          ← zpow_add₀ hϖ, add_sub_cancel, ← map_mul, hu], neg_add_cancel]
  have reduce_top : ∃ g' : GL (Fin 2) D.quadField, g'.1 0 1 = 0 ∧
      g' • BruhatTits.stdLattice D.quadRing D.quadField 2 =
        g • BruhatTits.stdLattice D.quadRing D.quadField 2 := by
    by_cases h01 : g.1 0 1 = 0
    · exact ⟨g, h01, rfl⟩
    · by_cases h00 : g.1 0 0 = 0
      · exact ⟨g * swapGL, by simp [swapGL, Matrix.mul_apply, Fin.sum_univ_two, h00],
          by rw [mul_smul, MulAction.mem_stabilizer_iff.mp hswap]⟩
      · obtain ⟨n₁, u₁, h1⟩ := D.exists_eq_zpow_mul_unit_quadField h00
        obtain ⟨n₂, u₂, h2⟩ := D.exists_eq_zpow_mul_unit_quadField h01
        by_cases hle : n₁ ≤ n₂
        · obtain ⟨t, ht⟩ := elim_step g n₁ n₂ u₁ u₂ hle h1 h2
          exact ⟨g * shearGL t, ht, by rw [mul_smul, MulAction.mem_stabilizer_iff.mp (hshear t)]⟩
        · obtain ⟨t, ht⟩ := elim_step (g * swapGL) n₂ n₁ u₂ u₁ (by omega)
            (by simpa [swapGL, Matrix.mul_apply, Fin.sum_univ_two] using h2)
            (by simpa [swapGL, Matrix.mul_apply, Fin.sum_univ_two] using h1)
          exact ⟨(g * swapGL) * shearGL t, ht, by
            rw [mul_smul, MulAction.mem_stabilizer_iff.mp (hshear t),
              mul_smul, MulAction.mem_stabilizer_iff.mp hswap]⟩
  obtain ⟨g', hg'01, hg'_eq⟩ := reduce_top
  have hdet0 : g'.1 0 0 * g'.1 1 1 ≠ 0 := by
    have h := ((Matrix.isUnit_iff_isUnit_det g'.1).mp g'.isUnit).ne_zero
    rwa [Matrix.det_fin_two, hg'01, zero_mul, sub_zero] at h
  obtain ⟨r, u₁, hr⟩ := D.exists_eq_zpow_mul_unit_quadField (left_ne_zero_of_mul hdet0)
  obtain ⟨s, u₂, hs⟩ := D.exists_eq_zpow_mul_unit_quadField (right_ne_zero_of_mul hdet0)
  have hu₁ : algebraMap D.quadRing D.quadField (u₁ : D.quadRing) ≠ 0 :=
    fun h ↦ u₁.ne_zero (D.algebraMap_quad_injective (h.trans (map_zero _).symm))
  have hu₂ : algebraMap D.quadRing D.quadField (u₂ : D.quadRing) ≠ 0 :=
    fun h ↦ u₂.ne_zero (D.algebraMap_quad_injective (h.trans (map_zero _).symm))
  let diagU : GL (Fin 2) D.quadField :=
    ⟨Matrix.diagonal ![algebraMap D.quadRing D.quadField ((u₁⁻¹ : D.quadRingˣ) : D.quadRing),
        algebraMap D.quadRing D.quadField ((u₂⁻¹ : D.quadRingˣ) : D.quadRing)],
     Matrix.diagonal ![algebraMap D.quadRing D.quadField (u₁ : D.quadRing),
        algebraMap D.quadRing D.quadField (u₂ : D.quadRing)],
     Matrix.ext fun i j ↦ by
       fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hu₁, inv_mul_cancel₀ hu₂],
     Matrix.ext fun i j ↦ by
       fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hu₁, mul_inv_cancel₀ hu₂]⟩
  have hdiag : diagU ∈ MulAction.stabilizer (GL (Fin 2) D.quadField)
      (BruhatTits.stdLattice D.quadRing D.quadField 2) :=
    D.mem_stabilizer_of_entries_det_unit
      (fun i j ↦ by fin_cases i <;> fin_cases j <;>
        first | exact ⟨0, map_zero _⟩ | exact ⟨_, rfl⟩)
      ⟨u₁⁻¹ * u₂⁻¹, by simp [diagU, Matrix.det_diagonal]⟩
  refine ⟨r, s, g'.1 1 0 * algebraMap D.quadRing D.quadField
    ((u₁⁻¹ : D.quadRingˣ) : D.quadRing), ?_⟩
  rw [← hg'_eq, show g' • BruhatTits.stdLattice D.quadRing D.quadField 2 =
    (g' * diagU) • BruhatTits.stdLattice D.quadRing D.quadField 2 by
    rw [mul_smul, MulAction.mem_stabilizer_iff.mp hdiag]]
  congr 1; apply Units.ext; refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [lowerTriGL, diagU, Matrix.mul_apply, Fin.sum_univ_two, hg'01, hr, hs, mul_assoc,
      mul_inv_cancel₀ hu₁, mul_inv_cancel₀ hu₂]

theorem coe_scalar_zpow (D : UnramifiedQuadraticDVR) (k : ℤ) :
    (GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ k) : Matrix (Fin 2) (Fin 2) D.quadField) =
      Matrix.diagonal (fun _ ↦ (D.ϖUnit : D.quadField) ^ k) := by
  change Matrix.diagonal (fun _ ↦ ((D.ϖUnit ^ k : D.quadFieldˣ) : D.quadField)) = _
  simp only [Units.val_zpow_eq_zpow_val]

theorem lowerTriGL_dual_eq_scalar_iff (D : UnramifiedQuadraticDVR) (t r s : ℤ)
    (c : D.quadField) :
    D.dualLat (D.lowerTriGL r s c • BruhatTits.stdLattice D.quadRing D.quadField 2) =
      GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ (-t)) •
        (D.lowerTriGL r s c • BruhatTits.stdLattice D.quadRing D.quadField 2) ↔
      r + s = t ∧ 0 ≤ 2 * s - t ∧
        ∃ u : D.quadRing, c = (D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField u ∧
          (D.quadToModPow (2 * s - t).toNat u).norm = 1 := by
  have hϖ := D.ϖUnit.ne_zero
  let g := D.lowerTriGL r s c
  let Hgl := GeneralLinearGroup.mk'' D.u11Form D.u11Form_det_isUnit
  let M := BruhatTits.sigmaTransposeGL D.quadSigma g * Hgl *
    (GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ (-t)) * g)
  rw [show D.dualLat (g • BruhatTits.stdLattice D.quadRing D.quadField 2) =
      GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ (-t)) •
        (g • BruhatTits.stdLattice D.quadRing D.quadField 2) ↔
      M ∈ MulAction.stabilizer (GL (Fin 2) D.quadField)
        (BruhatTits.stdLattice D.quadRing D.quadField 2) by
    rw [dualLat, BruhatTits.dualLattice_smul_stdLattice, ← mul_smul, ← inv_smul_eq_iff, ← mul_smul,
      ← MulAction.mem_stabilizer_iff, ← Subgroup.inv_mem_iff]
    simp only [M, Hgl, _root_.mul_inv_rev, inv_inv, mul_assoc]]
  have hσϖz : ∀ k : ℤ, D.quadSigma ((D.ϖUnit : D.quadField) ^ k) = (D.ϖUnit : D.quadField) ^ k :=
    fun k ↦ by rw [map_zpow₀, quadSigma_ϖUnit]
  have hM_val : M.1 =
      Matrix.of ![![(D.ϖUnit : D.quadField) ^ (-t) *
          ((D.ϖUnit : D.quadField) ^ (2 * r) - D.quadSigma c * c),
          -((D.ϖUnit : D.quadField) ^ (s - t) * D.quadSigma c)],
        ![-((D.ϖUnit : D.quadField) ^ (s - t) * c),
          -((D.ϖUnit : D.quadField) ^ (2 * s - t))]] := by
    have hσg : (BruhatTits.sigmaTransposeGL D.quadSigma g).1 =
        Matrix.of ![![(D.ϖUnit : D.quadField) ^ r, D.quadSigma c],
          ![0, (D.ϖUnit : D.quadField) ^ s]] := by
      rw [BruhatTits.coe_sigmaTransposeGL, coe_lowerTriGL]
      refine Matrix.ext fun a b ↦ ?_
      fin_cases a <;> fin_cases b <;>
        simp [D.star_ϖQuad]
    refine Matrix.ext fun i j ↦ ?_
    rw [show M.1 = (BruhatTits.sigmaTransposeGL D.quadSigma g).1 * D.u11Form *
        ((GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ (-t))).1 * g.1) by rfl,
      hσg, D.coe_scalar_zpow (-t), coe_lowerTriGL]
    fin_cases i <;> fin_cases j <;>
      simp only [u11Form, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_mul,
        add_zero, zero_add, mul_one, mul_neg, neg_mul]
    · rw [show (D.ϖUnit : D.quadField) ^ r *
        ((D.ϖUnit : D.quadField) ^ (-t) * (D.ϖUnit : D.quadField) ^ r) =
        (D.ϖUnit : D.quadField) ^ (-t) * (D.ϖUnit : D.quadField) ^ (2 * r) by
        rw [mul_left_comm, ← zpow_add₀ hϖ, ← two_mul]]; ring
    · rw [show -(D.quadSigma c * ((D.ϖUnit : D.quadField) ^ (-t) * (D.ϖUnit : D.quadField) ^ s)) =
        -((D.ϖUnit : D.quadField) ^ (s - t) * D.quadSigma c) by
        rw [← zpow_add₀ hϖ, show -t + s = s - t by ring, mul_comm]]
    · rw [show -((D.ϖUnit : D.quadField) ^ s * ((D.ϖUnit : D.quadField) ^ (-t) * c)) =
        -((D.ϖUnit : D.quadField) ^ (s - t) * c) by
        rw [← mul_assoc, ← zpow_add₀ hϖ, show s + -t = s - t by ring]]
    · rw [show -((D.ϖUnit : D.quadField) ^ s *
        ((D.ϖUnit : D.quadField) ^ (-t) * (D.ϖUnit : D.quadField) ^ s)) =
        -((D.ϖUnit : D.quadField) ^ (2 * s - t)) by
        rw [← mul_assoc, ← zpow_add₀ hϖ, ← zpow_add₀ hϖ, show s + -t + s = 2 * s - t by ring]]
  have hMdet : M.1.det = -((D.ϖUnit : D.quadField) ^ (2 * (r + s - t))) := by
    rw [hM_val, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (D.ϖUnit : D.quadField) ^ (-t) * (D.ϖUnit : D.quadField) ^ (2 * r) *
        (D.ϖUnit : D.quadField) ^ (2 * s - t) = (D.ϖUnit : D.quadField) ^ (2 * (r + s - t)) := by
      rw [← zpow_add₀ hϖ, ← zpow_add₀ hϖ]; congr 1; ring
    have h2 : (D.ϖUnit : D.quadField) ^ (-t) * (D.ϖUnit : D.quadField) ^ (2 * s - t) =
        (D.ϖUnit : D.quadField) ^ (s - t) * (D.ϖUnit : D.quadField) ^ (s - t) := by
      rw [← zpow_add₀ hϖ, ← zpow_add₀ hϖ]; congr 1; ring
    linear_combination -h1 + (D.quadSigma c * c) * h2
  have hmul_star : ∀ u : D.quadRing, algebraMap D.quadRing D.quadField (star u) *
      algebraMap D.quadRing D.quadField u =
      algebraMap D.quadRing D.quadField (algebraMap D.A D.quadRing u.norm) := fun u ↦ by
    rw [← map_mul, mul_comm, QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  constructor
  · intro hM
    obtain ⟨w, hw⟩ := D.det_unit_of_mem_stabilizer hM
    have hdet_eq : (D.ϖUnit : D.quadField) ^ (2 * (r + s - t)) =
        algebraMap D.quadRing D.quadField (-w : D.quadRing) := by rw [map_neg, ← hw, hMdet, neg_neg]
    have hdet_inv : (D.ϖUnit : D.quadField) ^ (-(2 * (r + s - t))) =
        algebraMap D.quadRing D.quadField (-(w⁻¹ : D.quadRingˣ) : D.quadRing) :=
      mul_left_cancel₀ (zpow_ne_zero _ hϖ) (by
        rw [← zpow_add₀ hϖ, add_neg_cancel, zpow_zero, hdet_eq, ← map_mul, neg_mul_neg,
          Units.mul_inv, map_one])
    have hge : 0 ≤ 2 * (r + s - t) := (D.zpow_ϖUnit_mem_range_iff _).mp ⟨-w, hdet_eq.symm⟩
    have hle : 0 ≤ -(2 * (r + s - t)) := (D.zpow_ϖUnit_mem_range_iff _).mp ⟨-w⁻¹, hdet_inv.symm⟩
    have hrs : r + s = t := by omega
    rw [BruhatTits.mem_stabilizer_stdLattice_iff] at hM
    have hs_ge : 0 ≤ 2 * s - t := (D.zpow_ϖUnit_mem_range_iff _).mp (by
      rcases hM.1 1 1 with ⟨z, hz⟩; rw [hM_val] at hz; exact ⟨-z, by rw [map_neg, hz]; simp⟩)
    rcases hM.1 1 0 with ⟨u', hu'⟩; rw [hM_val] at hu'
    let u : D.quadRing := -u'
    have hc : c = (D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField u := by
      have h10 : (D.ϖUnit : D.quadField) ^ (s - t) * c = algebraMap D.quadRing D.quadField u := by
        rw [map_neg, hu']; simp
      rw [← h10, ← mul_assoc, ← zpow_add₀ hϖ, show r + (s - t) = 0 by omega, zpow_zero, one_mul]
    refine ⟨hrs, hs_ge, u, hc, ?_⟩
    rcases hM.1 0 0 with ⟨z, hz⟩; rw [hM_val] at hz
    simp only [Matrix.of_apply, Matrix.cons_val_zero] at hz
    rw [hc, map_mul, hσϖz, quadSigma_algebraMap] at hz
    have h00_eq : algebraMap D.quadRing D.quadField z =
        (D.ϖUnit : D.quadField) ^ (-(2 * s - t)) *
          algebraMap D.quadRing D.quadField (1 - algebraMap D.A D.quadRing u.norm) := by
      rw [hz, map_sub, map_one, ← hmul_star u,
        show (D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField (star u) *
          ((D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField u) =
          (D.ϖUnit : D.quadField) ^ (2 * r) * (algebraMap D.quadRing D.quadField (star u) *
            algebraMap D.quadRing D.quadField u) by
          rw [show (2 * r : ℤ) = r + r by ring, zpow_add₀ hϖ]; ring,
        ← mul_one_sub, ← mul_assoc, ← zpow_add₀ hϖ, show -t + 2 * r = -(2 * s - t) by omega]
    let d := (2 * s - t).toNat
    have hd_eq : (d : ℤ) = 2 * s - t := Int.toNat_of_nonneg hs_ge
    have hdiv : D.ϖQuad ^ d * z = 1 - algebraMap D.A D.quadRing u.norm :=
      D.algebraMap_quad_injective (by
        rw [map_mul, map_pow, ← coe_ϖUnit, h00_eq, ← mul_assoc, ← zpow_natCast, hd_eq,
          ← zpow_add₀ hϖ, add_neg_cancel, zpow_zero, one_mul])
    rw [norm_quadToModPow, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨-z.re, ?_⟩
    have hre := congrArg QuadraticAlgebra.re hdiv
    rw [show (D.ϖQuad ^ d * z).re = D.ϖ ^ d * z.re by
      simp [QuadraticAlgebra.re_mul, D.pow_ϖQuad_re d, D.pow_ϖQuad_im d]] at hre
    change D.ϖ ^ d * z.re = 1 - u.norm at hre; linear_combination hre
  · rintro ⟨hrs, hs_ge, u, rfl, hnorm⟩
    refine D.mem_stabilizer_of_entries_det_unit ?_ ⟨-1, by
      rw [hMdet, show r + s - t = 0 by omega, mul_zero, zpow_zero]; simp⟩
    let d := (2 * s - t).toNat
    have hd_eq : (d : ℤ) = 2 * s - t := Int.toNat_of_nonneg hs_ge
    rw [norm_quadToModPow, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hnorm
    rcases hnorm with ⟨q, hq⟩
    intro i j; rw [hM_val]; fin_cases i <;> fin_cases j
    · refine ⟨algebraMap D.A D.quadRing (-q), ?_⟩
      change _ = (D.ϖUnit : D.quadField) ^ (-t) *
        ((D.ϖUnit : D.quadField) ^ (2 * r) -
          D.quadSigma ((D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField u) *
          ((D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField u))
      rw [map_mul, hσϖz, quadSigma_algebraMap]
      have hq' : algebraMap D.A D.quadRing (1 - u.norm) =
          D.ϖQuad ^ d * algebraMap D.A D.quadRing (-q) := by
        rw [show 1 - u.norm = D.ϖ ^ d * (-q) by linear_combination -hq, map_mul, map_pow,
          ← D.ϖQuad_def]
      have h1 : algebraMap D.quadRing D.quadField (algebraMap D.A D.quadRing (-q)) =
          (D.ϖUnit : D.quadField) ^ (-(2 * s - t)) *
            (1 - algebraMap D.quadRing D.quadField (star u) *
              algebraMap D.quadRing D.quadField u) := by
        rw [hmul_star u, ← map_one (algebraMap D.quadRing D.quadField), ← map_sub,
          show (1 : D.quadRing) - algebraMap D.A D.quadRing u.norm =
            algebraMap D.A D.quadRing (1 - u.norm) by rw [map_sub, map_one],
          hq', map_mul, map_pow, ← coe_ϖUnit, ← mul_assoc, ← zpow_natCast, hd_eq,
          ← zpow_add₀ hϖ, neg_add_cancel, zpow_zero, one_mul]
      rw [h1, show -(2 * s - t) = -t + 2 * r by omega, zpow_add₀ hϖ, mul_assoc, mul_one_sub,
        show (D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField (star u) *
          ((D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField u) =
          (D.ϖUnit : D.quadField) ^ (2 * r) * (algebraMap D.quadRing D.quadField (star u) *
            algebraMap D.quadRing D.quadField u) by
          rw [show (2 * r : ℤ) = r + r by ring, zpow_add₀ hϖ]; ring]
    · refine ⟨-(star u), ?_⟩
      change _ = -((D.ϖUnit : D.quadField) ^ (s - t) *
        D.quadSigma ((D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField u))
      rw [map_mul, hσϖz, quadSigma_algebraMap, map_neg, ← mul_assoc, ← zpow_add₀ hϖ,
        show s - t + r = 0 by omega, zpow_zero, one_mul]
    · refine ⟨-u, ?_⟩
      change _ = -((D.ϖUnit : D.quadField) ^ (s - t) *
        ((D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField u))
      rw [map_neg, ← mul_assoc, ← zpow_add₀ hϖ, show s - t + r = 0 by omega, zpow_zero, one_mul]
    · refine ⟨-(D.ϖQuad ^ d), ?_⟩
      change _ = -((D.ϖUnit : D.quadField) ^ (2 * s - t))
      rw [map_neg, map_pow, ← coe_ϖUnit, ← zpow_natCast, hd_eq]

theorem lowerTriGL_zero (D : UnramifiedQuadraticDVR) : D.lowerTriGL 0 0 0 = 1 :=
  Units.ext (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [lowerTriGL])

theorem dualLat_stdLattice_eq_self (D : UnramifiedQuadraticDVR) :
    D.IsSelfDualLat (BruhatTits.stdLattice D.quadRing D.quadField 2) := by
  have : Subsingleton (D.modPow 0) := Ideal.Quotient.subsingleton_iff.mpr (by simp)
  simpa [IsSelfDualLat, D.lowerTriGL_zero] using (D.lowerTriGL_dual_eq_scalar_iff 0 0 0 0).mpr
    ⟨rfl, by omega, 0, by simp,
      by change (D.quadToModPow 0 0).norm = 1; exact Subsingleton.elim _ _⟩

/-- Distance-`d` Hermitian lattice in the `U(1, 1)` Bruhat–Tits tree parametrized by `u` mod `ϖ^d`
with `norm u = 1`. Even `d = 2k` gives self-dual lattices; odd `d = 2k + 1` gives `ϖ`-modular
lattices. -/
noncomputable def hermitianLatticeAt (D : UnramifiedQuadraticDVR) (d : ℕ)
    (u : {u : D.quadModPow d // u.norm = 1}) :
    BruhatTits.FullRankLattice D.quadRing D.quadField 2 :=
  D.lowerTriGL (-((d / 2 : ℕ) : ℤ)) (((d + 1) / 2 : ℕ) : ℤ)
    ((D.ϖUnit : D.quadField) ^ (-((d / 2 : ℕ) : ℤ)) *
      algebraMap D.quadRing D.quadField (D.quadToModPow_surjective d u.1).choose) •
    BruhatTits.stdLattice D.quadRing D.quadField 2

/-- Even-distance (`d = 2k`) self-dual lattice parametrized by `u` mod `ϖ^(2k)` (`norm u = 1`). -/
noncomputable abbrev evenLattice (D : UnramifiedQuadraticDVR) (k : ℕ)
    (u : {u : D.quadModPow (2 * k) // u.norm = 1}) :
    BruhatTits.FullRankLattice D.quadRing D.quadField 2 :=
  D.hermitianLatticeAt (2 * k) u

/-- Odd-distance (`d = 2k + 1`) `ϖ`-modular lattice parametrized by `u` mod `ϖ^(2k + 1)`. -/
noncomputable abbrev oddLattice (D : UnramifiedQuadraticDVR) (k : ℕ)
    (u : {u : D.quadModPow (2 * k + 1) // u.norm = 1}) :
    BruhatTits.FullRankLattice D.quadRing D.quadField 2 :=
  D.hermitianLatticeAt (2 * k + 1) u

private theorem hermitianLatticeAt_eq_of_lift (D : UnramifiedQuadraticDVR) (d : ℕ)
    (u : {u : D.quadModPow d // u.norm = 1}) (w : D.quadRing) (hw : D.quadToModPow d w = u.1) :
    D.hermitianLatticeAt d u =
      D.lowerTriGL (-((d / 2 : ℕ) : ℤ)) (((d + 1) / 2 : ℕ) : ℤ)
        ((D.ϖUnit : D.quadField) ^ (-((d / 2 : ℕ) : ℤ)) * algebraMap D.quadRing D.quadField w) •
        BruhatTits.stdLattice D.quadRing D.quadField 2 := by
  have hϖ := D.ϖUnit.ne_zero
  rw [hermitianLatticeAt, D.lowerTriGL_smul_eq_iff]
  refine ⟨rfl, rfl, ?_⟩
  rcases (D.quadToModPow_eq_iff d).mp
    (hw.trans (D.quadToModPow_surjective d u.1).choose_spec.symm) with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  rw [← mul_sub, ← map_sub, hq, map_mul, map_pow, ← coe_ϖUnit, ← zpow_natCast, ← mul_assoc,
    ← mul_assoc, ← zpow_add₀ hϖ, ← zpow_add₀ hϖ,
    show -(((d + 1) / 2 : ℕ) : ℤ) + -((d / 2 : ℕ) : ℤ) + (d : ℤ) = 0 by omega, zpow_zero, one_mul]

theorem hermitianLatticeAt_isSelfDual_of_even (D : UnramifiedQuadraticDVR) {d : ℕ}
    (hd : d % 2 = 0) (u : {u : D.quadModPow d // u.norm = 1}) :
    D.IsSelfDualLat (D.hermitianLatticeAt d u) := by
  simpa [IsSelfDualLat, hermitianLatticeAt] using
    (D.lowerTriGL_dual_eq_scalar_iff 0 (-((d / 2 : ℕ) : ℤ)) (((d + 1) / 2 : ℕ) : ℤ) _).mpr
      ⟨by omega, by omega, (D.quadToModPow_surjective d u.1).choose, rfl, by
        rw [show (2 * (((d + 1) / 2 : ℕ) : ℤ) - 0).toNat = d by omega,
          (D.quadToModPow_surjective d u.1).choose_spec]; exact u.2⟩

theorem hermitianLatticeAt_isPiModular_of_odd (D : UnramifiedQuadraticDVR) {d : ℕ}
    (hd : d % 2 ≠ 0) (u : {u : D.quadModPow d // u.norm = 1}) :
    D.IsPiModularLat (D.hermitianLatticeAt d u) := by
  simpa [IsPiModularLat, hermitianLatticeAt] using
    (D.lowerTriGL_dual_eq_scalar_iff 1 (-((d / 2 : ℕ) : ℤ)) (((d + 1) / 2 : ℕ) : ℤ) _).mpr
      ⟨by omega, by omega, (D.quadToModPow_surjective d u.1).choose, rfl, by
        rw [show (2 * (((d + 1) / 2 : ℕ) : ℤ) - 1).toNat = d by omega,
          (D.quadToModPow_surjective d u.1).choose_spec]; exact u.2⟩

theorem evenLattice_isSelfDual (D : UnramifiedQuadraticDVR) (k : ℕ)
    (u : {u : D.quadModPow (2 * k) // u.norm = 1}) : D.IsSelfDualLat (D.evenLattice k u) :=
  D.hermitianLatticeAt_isSelfDual_of_even (by omega) u

theorem oddLattice_isPiModular (D : UnramifiedQuadraticDVR) (k : ℕ)
    (u : {u : D.quadModPow (2 * k + 1) // u.norm = 1}) : D.IsPiModularLat (D.oddLattice k u) :=
  D.hermitianLatticeAt_isPiModular_of_odd (by omega) u

theorem hermitianLatticeAt_eq_iff (D : UnramifiedQuadraticDVR) {d₁ d₂ : ℕ}
    {u₁ : {u : D.quadModPow d₁ // u.norm = 1}} {u₂ : {u : D.quadModPow d₂ // u.norm = 1}} :
    D.hermitianLatticeAt d₁ u₁ = D.hermitianLatticeAt d₂ u₂ ↔ ∃ hd : d₁ = d₂, hd ▸ u₁ = u₂ := by
  have hϖ := D.ϖUnit.ne_zero
  constructor
  · intro heq; rw [hermitianLatticeAt, hermitianLatticeAt, D.lowerTriGL_smul_eq_iff] at heq
    rcases heq with ⟨hr, hs, q, hq⟩
    have hd : d₁ = d₂ := by omega
    subst hd; refine ⟨rfl, Subtype.ext ?_⟩
    have hdiv : D.ϖQuad ^ d₁ * q = (D.quadToModPow_surjective d₁ u₂.1).choose -
        (D.quadToModPow_surjective d₁ u₁.1).choose := D.algebraMap_quad_injective (by
      rw [map_mul, map_pow, ← coe_ϖUnit, hq, ← mul_sub, ← mul_assoc, ← mul_assoc, ← zpow_natCast,
        ← zpow_add₀ hϖ, ← zpow_add₀ hϖ,
        show (d₁ : ℤ) + -(((d₁ + 1) / 2 : ℕ) : ℤ) + -((d₁ / 2 : ℕ) : ℤ) = 0 by omega,
        zpow_zero, one_mul, map_sub])
    rw [← (D.quadToModPow_surjective d₁ u₁.1).choose_spec,
      ← (D.quadToModPow_surjective d₁ u₂.1).choose_spec]
    exact ((D.quadToModPow_eq_iff d₁).mpr ⟨q, hdiv.symm⟩).symm
  · rintro ⟨rfl, rfl⟩; rfl

theorem hermitianLatticeAt_injective (D : UnramifiedQuadraticDVR) (d : ℕ) :
    Function.Injective (D.hermitianLatticeAt d) := fun _ _ h ↦
  let ⟨_, hu⟩ := D.hermitianLatticeAt_eq_iff.mp h; hu

theorem evenLattice_eq_iff (D : UnramifiedQuadraticDVR) {k₁ k₂ : ℕ}
    {u₁ : {u : D.quadModPow (2 * k₁) // u.norm = 1}}
    {u₂ : {u : D.quadModPow (2 * k₂) // u.norm = 1}} :
    D.evenLattice k₁ u₁ = D.evenLattice k₂ u₂ ↔ ∃ hk : k₁ = k₂, hk ▸ u₁ = u₂ := by
  rw [evenLattice, evenLattice, D.hermitianLatticeAt_eq_iff]
  constructor
  · rintro ⟨hd, hu⟩
    have hk : k₁ = k₂ := by omega
    subst hk
    exact ⟨rfl, hu⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

theorem oddLattice_eq_iff (D : UnramifiedQuadraticDVR) {k₁ k₂ : ℕ}
    {u₁ : {u : D.quadModPow (2 * k₁ + 1) // u.norm = 1}}
    {u₂ : {u : D.quadModPow (2 * k₂ + 1) // u.norm = 1}} :
    D.oddLattice k₁ u₁ = D.oddLattice k₂ u₂ ↔ ∃ hk : k₁ = k₂, hk ▸ u₁ = u₂ := by
  rw [oddLattice, oddLattice, D.hermitianLatticeAt_eq_iff]
  constructor
  · rintro ⟨hd, hu⟩
    have hk : k₁ = k₂ := by omega
    subst hk
    exact ⟨rfl, hu⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

theorem evenLattice_ne_stdLattice (D : UnramifiedQuadraticDVR) {k : ℕ} (hk : 1 ≤ k)
    (u : {u : D.quadModPow (2 * k) // u.norm = 1}) :
    D.evenLattice k u ≠ BruhatTits.stdLattice D.quadRing D.quadField 2 := by
  intro heq; rw [evenLattice, hermitianLatticeAt] at heq
  conv at heq => rhs; rw [show BruhatTits.stdLattice D.quadRing D.quadField 2 =
    D.lowerTriGL 0 0 0 • BruhatTits.stdLattice D.quadRing D.quadField 2 by
    rw [D.lowerTriGL_zero, one_smul]]
  rw [D.lowerTriGL_smul_eq_iff] at heq; omega

/-- Complete exhaustion of self-dual lattices in the Bruhat–Tits tree of `U(1, 1)`. -/
theorem exists_eq_stdLattice_or_evenLattice_of_isSelfDual (D : UnramifiedQuadraticDVR)
    {L : BruhatTits.FullRankLattice D.quadRing D.quadField 2} (hL : D.IsSelfDualLat L) :
    L = BruhatTits.stdLattice D.quadRing D.quadField 2 ∨
      ∃ (k : ℕ) (_ : 1 ≤ k) (u : {u : D.quadModPow (2 * k) // u.norm = 1}),
        L = D.evenLattice k u := by
  obtain ⟨r, s, c, rfl⟩ := D.exists_lowerTriGL_smul_stdLattice L
  rcases (D.lowerTriGL_dual_eq_scalar_iff 0 r s c).mp (by simpa [IsSelfDualLat] using hL) with
    ⟨hrs, hs_ge, w, rfl, hnorm⟩
  let k : ℕ := s.toNat
  rw [show (2 * s - 0).toNat = 2 * k by omega] at hnorm
  by_cases hk0 : k = 0
  · left
    conv_rhs => rw [show BruhatTits.stdLattice D.quadRing D.quadField 2 =
      D.lowerTriGL 0 0 0 • BruhatTits.stdLattice D.quadRing D.quadField 2 by
      rw [D.lowerTriGL_zero, one_smul]]
    rw [D.lowerTriGL_smul_eq_iff]
    exact ⟨by omega, by omega, ⟨-w, by rw [show s = 0 by omega, show r = 0 by omega]; simp⟩⟩
  · right
    refine ⟨k, Nat.pos_of_ne_zero hk0, ⟨D.quadToModPow (2 * k) w, hnorm⟩, ?_⟩
    rw [evenLattice, D.hermitianLatticeAt_eq_of_lift (2 * k) _ w rfl,
      show -(((2 * k) / 2 : ℕ) : ℤ) = r by omega, show (((2 * k + 1) / 2 : ℕ) : ℤ) = s by omega]

/-- Complete exhaustion of `ϖ`-modular lattices in the Bruhat–Tits tree of `U(1, 1)`. -/
theorem exists_eq_oddLattice_of_isPiModular (D : UnramifiedQuadraticDVR)
    {L : BruhatTits.FullRankLattice D.quadRing D.quadField 2} (hL : D.IsPiModularLat L) :
    ∃ (k : ℕ) (u : {u : D.quadModPow (2 * k + 1) // u.norm = 1}), L = D.oddLattice k u := by
  obtain ⟨r, s, c, rfl⟩ := D.exists_lowerTriGL_smul_stdLattice L
  rcases (D.lowerTriGL_dual_eq_scalar_iff 1 r s c).mp (by simpa [IsPiModularLat] using hL) with
    ⟨hrs, hs_ge, w, rfl, hnorm⟩
  let k : ℕ := (s - 1).toNat
  rw [show (2 * s - 1).toNat = 2 * k + 1 by omega] at hnorm
  refine ⟨k, ⟨D.quadToModPow (2 * k + 1) w, hnorm⟩, ?_⟩
  rw [oddLattice, D.hermitianLatticeAt_eq_of_lift (2 * k + 1) _ w rfl,
    show -(((2 * k + 1) / 2 : ℕ) : ℤ) = r by omega,
    show (((2 * k + 1 + 1) / 2 : ℕ) : ℤ) = s by omega]

/-- Diagonal element `diag(γ₁, γ₂) ∈ U(1, 1)` with `γ₁, γ₂ ∈ B` of norm `1`. -/
def diagUnitaryGL (D : UnramifiedQuadraticDVR) (γ₁ γ₂ : D.quadRing)
    (h₁ : γ₁.norm = 1) (h₂ : γ₂.norm = 1) : GL (Fin 2) D.quadField where
  val := Matrix.diagonal ![algebraMap D.quadRing D.quadField γ₁,
    algebraMap D.quadRing D.quadField γ₂]
  inv := Matrix.diagonal ![algebraMap D.quadRing D.quadField (star γ₁),
    algebraMap D.quadRing D.quadField (star γ₂)]
  val_inv := Matrix.ext fun i j ↦ by
    have hm₁ : γ₁ * star γ₁ = 1 := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h₁, map_one]
    have hm₂ : γ₂ * star γ₂ = 1 := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h₂, map_one]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ← map_mul, hm₁, hm₂]
  inv_val := Matrix.ext fun i j ↦ by
    have hm₁ : star γ₁ * γ₁ = 1 := by
      rw [mul_comm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h₁, map_one]
    have hm₂ : star γ₂ * γ₂ = 1 := by
      rw [mul_comm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h₂, map_one]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ← map_mul, hm₁, hm₂]

theorem coe_diagUnitaryGL (D : UnramifiedQuadraticDVR) (γ₁ γ₂ : D.quadRing)
    (h₁ : γ₁.norm = 1) (h₂ : γ₂.norm = 1) :
    (D.diagUnitaryGL γ₁ γ₂ h₁ h₂ : Matrix (Fin 2) (Fin 2) D.quadField) =
      Matrix.diagonal ![algebraMap D.quadRing D.quadField γ₁,
        algebraMap D.quadRing D.quadField γ₂] := by rfl

theorem diagUnitaryGL_mem_unitaryGroup (D : UnramifiedQuadraticDVR) (γ₁ γ₂ : D.quadRing)
    (h₁ : γ₁.norm = 1) (h₂ : γ₂.norm = 1) :
    D.diagUnitaryGL γ₁ γ₂ h₁ h₂ ∈ BruhatTits.unitaryGroup D.quadSigma D.u11Form := by
  have hm₁ : star γ₁ * γ₁ = 1 := by
    rw [mul_comm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h₁, map_one]
  have hm₂ : star γ₂ * γ₂ = 1 := by
    rw [mul_comm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h₂, map_one]
  rw [BruhatTits.mem_unitaryGroup_iff]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [diagUnitaryGL, u11Form, Matrix.mul_apply, Fin.sum_univ_two, ← map_mul, hm₁, hm₂]

theorem diagUnitaryGL_smul_stdLattice (D : UnramifiedQuadraticDVR) (γ₁ γ₂ : D.quadRing)
    (h₁ : γ₁.norm = 1) (h₂ : γ₂.norm = 1) :
    D.diagUnitaryGL γ₁ γ₂ h₁ h₂ • BruhatTits.stdLattice D.quadRing D.quadField 2 =
      BruhatTits.stdLattice D.quadRing D.quadField 2 := by
  rw [← MulAction.mem_stabilizer_iff]
  have hu : IsUnit (γ₁ * γ₂) :=
    QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (by rw [map_mul, h₁, h₂, mul_one]; exact isUnit_one)
  exact D.mem_stabilizer_of_entries_det_unit
    (fun i j ↦ by fin_cases i <;> fin_cases j <;>
      first | exact ⟨0, map_zero _⟩ | exact ⟨_, rfl⟩)
    ⟨hu.unit, by simp [diagUnitaryGL, Matrix.det_diagonal]⟩

private theorem dvd_ϖQuad_pow_iff_le (D : UnramifiedQuadraticDVR) {z : D.quadRing} {m d : ℕ}
    (hm : Associated z (D.ϖQuad ^ m)) : D.ϖQuad ^ d ∣ z ↔ d ≤ m := by
  refine ⟨fun hd ↦ by_contra fun hlt ↦ ?_, fun hle ↦ (pow_dvd_pow D.ϖQuad hle).trans hm.symm.dvd⟩
  push Not at hlt
  rcases ((pow_dvd_pow D.ϖQuad hlt).trans hd).trans hm.dvd with ⟨q, hq⟩
  exact D.not_dvd_pow_succ_of_associated (Associated.refl (D.ϖ ^ m)) ⟨q.re, by
    simpa [QuadraticAlgebra.re_mul, D.pow_ϖQuad_re, D.pow_ϖQuad_im] using
      congrArg QuadraticAlgebra.re hq⟩

private theorem isUnit_of_quadToModPow_norm_one (D : UnramifiedQuadraticDVR) {d : ℕ} (hd : 1 ≤ d)
    {w : D.quadRing} (hw : (D.quadToModPow d w).norm = 1) : IsUnit w := by
  refine QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (D.isUnit_of_not_dvd_ϖ fun hdvd ↦ ?_)
  rw [norm_quadToModPow, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hw
  exact D.irreducible_ϖ.not_isUnit (isUnit_of_dvd_one (by
    simpa using dvd_sub hdvd ((dvd_pow_self D.ϖ (by omega)).trans hw)))

/-- Exact characterization of stabilization of `hermitianLatticeAt d u` (`d ≥ 1`) by
`diag(γ₁, γ₂)`. -/
theorem diagUnitaryGL_smul_hermitianLatticeAt_iff (D : UnramifiedQuadraticDVR)
    (γ₁ γ₂ : D.quadRing) (h₁ : γ₁.norm = 1) (h₂ : γ₂.norm = 1) {m d : ℕ} (hd : 1 ≤ d)
    (hm : Associated (γ₁ - γ₂) (D.ϖQuad ^ m)) (u : {u : D.quadModPow d // u.norm = 1}) :
    D.diagUnitaryGL γ₁ γ₂ h₁ h₂ • D.hermitianLatticeAt d u = D.hermitianLatticeAt d u ↔
      d ≤ m := by
  have hϖ := D.ϖUnit.ne_zero
  let r : ℤ := -((d / 2 : ℕ) : ℤ); let s : ℤ := (((d + 1) / 2 : ℕ) : ℤ)
  have hsr : s - r = d := by omega
  let w := (D.quadToModPow_surjective d u.1).choose
  have hw : IsUnit w := D.isUnit_of_quadToModPow_norm_one hd
    (by rw [(D.quadToModPow_surjective d u.1).choose_spec]; exact u.2)
  let g := D.lowerTriGL r s ((D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField w)
  let Q := g⁻¹ * D.diagUnitaryGL γ₁ γ₂ h₁ h₂ * g
  rw [show D.diagUnitaryGL γ₁ γ₂ h₁ h₂ • D.hermitianLatticeAt d u = D.hermitianLatticeAt d u ↔
      Q ∈ MulAction.stabilizer (GL (Fin 2) D.quadField)
        (BruhatTits.stdLattice D.quadRing D.quadField 2) by
    change D.diagUnitaryGL γ₁ γ₂ h₁ h₂ • (g • BruhatTits.stdLattice D.quadRing D.quadField 2) =
      g • BruhatTits.stdLattice D.quadRing D.quadField 2 ↔ _
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]]
  have hQ_val : Q.1 =
      Matrix.of ![![algebraMap D.quadRing D.quadField γ₁, 0],
        ![(D.ϖUnit : D.quadField) ^ (r - s) * algebraMap D.quadRing D.quadField (w * (γ₂ - γ₁)),
          algebraMap D.quadRing D.quadField γ₂]] := by
    refine Matrix.ext fun i j ↦ ?_
    rw [show Q.1 = (g⁻¹ : GL (Fin 2) D.quadField).1 * (D.diagUnitaryGL γ₁ γ₂ h₁ h₂).1 * g.1 by rfl,
      coe_inv_lowerTriGL, coe_lowerTriGL]
    fin_cases i <;> fin_cases j <;>
      simp only [diagUnitaryGL, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero,
        zero_mul, add_zero, zero_add, map_mul, map_sub]
    · rw [mul_comm _ ((D.ϖUnit : D.quadField) ^ r), ← mul_assoc, ← zpow_add₀ hϖ, add_neg_cancel,
        zpow_zero, one_mul]
    · rw [show -((D.ϖUnit : D.quadField) ^ (-r - s) *
            ((D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField w)) *
            algebraMap D.quadRing D.quadField γ₁ * (D.ϖUnit : D.quadField) ^ r =
          -((D.ϖUnit : D.quadField) ^ (r - s) * (algebraMap D.quadRing D.quadField w *
            algebraMap D.quadRing D.quadField γ₁)) by
          rw [neg_mul, neg_mul]; congr 1
          calc (D.ϖUnit : D.quadField) ^ (-r - s) *
                ((D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField w) *
                algebraMap D.quadRing D.quadField γ₁ * (D.ϖUnit : D.quadField) ^ r
              = ((D.ϖUnit : D.quadField) ^ (-r - s) * (D.ϖUnit : D.quadField) ^ r *
                (D.ϖUnit : D.quadField) ^ r) * (algebraMap D.quadRing D.quadField w *
                algebraMap D.quadRing D.quadField γ₁) := by ring
            _ = _ := by rw [← zpow_add₀ hϖ, ← zpow_add₀ hϖ, show -r - s + r + r = r - s by ring],
        show (D.ϖUnit : D.quadField) ^ (-s) * algebraMap D.quadRing D.quadField γ₂ *
            ((D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField w) =
          (D.ϖUnit : D.quadField) ^ (r - s) * (algebraMap D.quadRing D.quadField w *
            algebraMap D.quadRing D.quadField γ₂) by
          calc (D.ϖUnit : D.quadField) ^ (-s) * algebraMap D.quadRing D.quadField γ₂ *
                ((D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField w)
              = ((D.ϖUnit : D.quadField) ^ (-s) * (D.ϖUnit : D.quadField) ^ r) *
                (algebraMap D.quadRing D.quadField w * algebraMap D.quadRing D.quadField γ₂) := by
                ring
            _ = _ := by rw [← zpow_add₀ hϖ, show -s + r = r - s by ring]]; ring
    · rw [mul_comm _ ((D.ϖUnit : D.quadField) ^ s), ← mul_assoc, ← zpow_add₀ hϖ, add_neg_cancel,
        zpow_zero, one_mul]
  constructor
  · intro hQ; rw [BruhatTits.mem_stabilizer_stdLattice_iff] at hQ
    rcases hQ.1 1 0 with ⟨q, hq⟩; rw [hQ_val] at hq
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hq
    have hdiv : D.ϖQuad ^ d * q = w * (γ₂ - γ₁) := D.algebraMap_quad_injective (by
      rw [map_mul, map_pow, ← coe_ϖUnit, hq, ← mul_assoc, ← zpow_natCast, ← hsr,
        ← zpow_add₀ hϖ, show s - r + (r - s) = 0 by ring, zpow_zero, one_mul])
    refine (D.dvd_ϖQuad_pow_iff_le hm).mp ?_
    rcases hw with ⟨u_w, hu_w⟩; rw [← hu_w] at hdiv
    refine ⟨-(((u_w⁻¹ : D.quadRingˣ) : D.quadRing) * q), ?_⟩
    have h' := congrArg (fun x ↦ -(((u_w⁻¹ : D.quadRingˣ) : D.quadRing) * x)) hdiv
    rw [← mul_assoc ((u_w⁻¹ : D.quadRingˣ) : D.quadRing) (u_w : D.quadRing),
      Units.inv_mul, one_mul, neg_sub] at h'; rw [← h']; ring
  · intro hle; rcases (D.dvd_ϖQuad_pow_iff_le hm).mpr hle with ⟨q, hq⟩
    have hu : IsUnit (γ₁ * γ₂) := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
      (by rw [map_mul, h₁, h₂, mul_one]; exact isUnit_one)
    refine D.mem_stabilizer_of_entries_det_unit (fun i j ↦ ?_)
      ⟨hu.unit, by rw [hQ_val, Matrix.det_fin_two]; simp⟩
    rw [hQ_val]; fin_cases i <;> fin_cases j
    · exact ⟨γ₁, rfl⟩
    · exact ⟨0, map_zero _⟩
    · refine ⟨-(w * q), ?_⟩
      change _ = (D.ϖUnit : D.quadField) ^ (r - s) *
        algebraMap D.quadRing D.quadField (w * (γ₂ - γ₁))
      rw [show w * (γ₂ - γ₁) = D.ϖQuad ^ d * (-(w * q)) by
        rw [show γ₂ - γ₁ = -(γ₁ - γ₂) by ring, hq]; ring,
        map_mul, map_pow, ← coe_ϖUnit, ← mul_assoc, ← zpow_natCast, ← hsr, ← zpow_add₀ hϖ,
        show r - s + (s - r) = 0 by ring, zpow_zero, one_mul]
    · exact ⟨γ₂, rfl⟩

theorem diagUnitaryGL_smul_evenLattice_iff (D : UnramifiedQuadraticDVR)
    (γ₁ γ₂ : D.quadRing) (h₁ : γ₁.norm = 1) (h₂ : γ₂.norm = 1) {m : ℕ}
    (hm : Associated (γ₁ - γ₂) (D.ϖQuad ^ m)) {k : ℕ} (hk : 1 ≤ k)
    (u : {u : D.quadModPow (2 * k) // u.norm = 1}) :
    D.diagUnitaryGL γ₁ γ₂ h₁ h₂ • D.evenLattice k u = D.evenLattice k u ↔ 2 * k ≤ m :=
  D.diagUnitaryGL_smul_hermitianLatticeAt_iff γ₁ γ₂ h₁ h₂ (by omega) hm u

theorem diagUnitaryGL_smul_oddLattice_iff (D : UnramifiedQuadraticDVR)
    (γ₁ γ₂ : D.quadRing) (h₁ : γ₁.norm = 1) (h₂ : γ₂.norm = 1) {m : ℕ}
    (hm : Associated (γ₁ - γ₂) (D.ϖQuad ^ m)) (k : ℕ)
    (u : {u : D.quadModPow (2 * k + 1) // u.norm = 1}) :
    D.diagUnitaryGL γ₁ γ₂ h₁ h₂ • D.oddLattice k u = D.oddLattice k u ↔ 2 * k + 1 ≤ m :=
  D.diagUnitaryGL_smul_hermitianLatticeAt_iff γ₁ γ₂ h₁ h₂ (by omega) hm u

/-- Subtype of self-dual lattices fixed by `γ : GL (Fin 2) D.quadField`. -/
abbrev SelfDualFixed (D : UnramifiedQuadraticDVR) (γ : GL (Fin 2) D.quadField) :=
  {L : BruhatTits.FullRankLattice D.quadRing D.quadField 2 // D.IsSelfDualLat L ∧ γ • L = L}

/-- Subtype of `ϖ`-modular lattices fixed by `γ : GL (Fin 2) D.quadField`. -/
abbrev PiModularFixed (D : UnramifiedQuadraticDVR) (γ : GL (Fin 2) D.quadField) :=
  {L : BruhatTits.FullRankLattice D.quadRing D.quadField 2 // D.IsPiModularLat L ∧ γ • L = L}

/-- Explicit bijection classifying all self-dual lattices fixed by `diagUnitaryGL D γ₁ γ₂`. -/
noncomputable def selfDualFixedEquiv (D : UnramifiedQuadraticDVR)
    (γ₁ γ₂ : D.quadRing) (h₁ : γ₁.norm = 1) (h₂ : γ₂.norm = 1) {m : ℕ}
    (hm : Associated (γ₁ - γ₂) (D.ϖQuad ^ m)) :
    (Unit ⊕ Σ k : Fin (m / 2), {u : D.quadModPow (2 * (k.1 + 1)) // u.norm = 1}) ≃
      D.SelfDualFixed (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) := by
  let f : (Unit ⊕ Σ k : Fin (m / 2), {u : D.quadModPow (2 * (k.1 + 1)) // u.norm = 1}) →
      D.SelfDualFixed (D.diagUnitaryGL γ₁ γ₂ h₁ h₂)
    | Sum.inl () => ⟨BruhatTits.stdLattice D.quadRing D.quadField 2,
        D.dualLat_stdLattice_eq_self, D.diagUnitaryGL_smul_stdLattice γ₁ γ₂ h₁ h₂⟩
    | Sum.inr ⟨k, u⟩ => ⟨D.evenLattice (k.1 + 1) u, D.evenLattice_isSelfDual (k.1 + 1) u,
        (D.diagUnitaryGL_smul_evenLattice_iff γ₁ γ₂ h₁ h₂ hm (Nat.succ_pos _) u).mpr (by omega)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (_ | ⟨k₁, u₁⟩) (_ | ⟨k₂, u₂⟩) h
    · rfl
    · exact (D.evenLattice_ne_stdLattice (Nat.succ_pos _) u₂ (congrArg Subtype.val h).symm).elim
    · exact (D.evenLattice_ne_stdLattice (Nat.succ_pos _) u₁ (congrArg Subtype.val h)).elim
    · rcases (D.evenLattice_eq_iff).mp (congrArg Subtype.val h) with ⟨hk, hu⟩
      have hk' : k₁ = k₂ := Fin.ext (by omega)
      subst hk'; congr 1; exact Sigma.ext rfl (heq_of_eq hu)
  · rintro ⟨L, hsd, hfix⟩
    rcases D.exists_eq_stdLattice_or_evenLattice_of_isSelfDual hsd with rfl | ⟨k, hk, u, rfl⟩
    · exact ⟨Sum.inl (), rfl⟩
    · have h2k : 2 * k ≤ m := (D.diagUnitaryGL_smul_evenLattice_iff γ₁ γ₂ h₁ h₂ hm hk u).mp hfix
      let k' : Fin (m / 2) := ⟨k - 1, by omega⟩
      have hk_eq : k'.1 + 1 = k := by dsimp [k']; omega
      refine ⟨Sum.inr ⟨k', hk_eq.symm ▸ u⟩, Subtype.ext ?_⟩
      exact (fun (a b : ℕ) (h : a = b) (v : {u : D.quadModPow (2 * b) // u.norm = 1}) ↦ by
        subst h; rfl : ∀ (a b : ℕ) (h : a = b) (v : {u : D.quadModPow (2 * b) // u.norm = 1}),
        D.evenLattice a (h.symm ▸ v) = D.evenLattice b v) (k'.1 + 1) k hk_eq u

/-- Explicit bijection classifying all `ϖ`-modular lattices fixed by `diagUnitaryGL D γ₁ γ₂`. -/
noncomputable def piModularFixedEquiv (D : UnramifiedQuadraticDVR)
    (γ₁ γ₂ : D.quadRing) (h₁ : γ₁.norm = 1) (h₂ : γ₂.norm = 1) {m : ℕ}
    (hm : Associated (γ₁ - γ₂) (D.ϖQuad ^ m)) :
    (Σ k : Fin ((m + 1) / 2), {u : D.quadModPow (2 * k.1 + 1) // u.norm = 1}) ≃
      D.PiModularFixed (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) := by
  let f : (Σ k : Fin ((m + 1) / 2), {u : D.quadModPow (2 * k.1 + 1) // u.norm = 1}) →
      D.PiModularFixed (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) :=
    fun ⟨k, u⟩ ↦ ⟨D.oddLattice k.1 u, D.oddLattice_isPiModular k.1 u,
      (D.diagUnitaryGL_smul_oddLattice_iff γ₁ γ₂ h₁ h₂ hm k.1 u).mpr (by omega)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨k₁, u₁⟩ ⟨k₂, u₂⟩ h
    rcases (D.oddLattice_eq_iff).mp (congrArg Subtype.val h) with ⟨hk, hu⟩
    have hk' : k₁ = k₂ := Fin.ext hk; subst hk'; exact Sigma.ext rfl (heq_of_eq hu)
  · rintro ⟨L, hpm, hfix⟩
    rcases D.exists_eq_oddLattice_of_isPiModular hpm with ⟨k, u, rfl⟩
    have h2k : 2 * k + 1 ≤ m := (D.diagUnitaryGL_smul_oddLattice_iff γ₁ γ₂ h₁ h₂ hm k u).mp hfix
    exact ⟨⟨⟨k, by omega⟩, u⟩, rfl⟩

/-- The distance-`d` shell of Hermitian lattices in the `U(1, 1)` Bruhat–Tits tree. -/
noncomputable abbrev HermitianLatticeShell (D : UnramifiedQuadraticDVR) (d : ℕ) :=
  Set.range (D.hermitianLatticeAt d)

/-- Finiteness of the distance-`d` Hermitian lattice shell. -/
noncomputable scoped instance instFintypeHermitianLatticeShell (D : UnramifiedQuadraticDVR)
    (d : ℕ) : Fintype (D.HermitianLatticeShell d) :=
  Fintype.ofEquiv {u : D.quadModPow d // u.norm = 1}
    (Equiv.ofInjective (D.hermitianLatticeAt d) (D.hermitianLatticeAt_injective d))

theorem card_hermitianLatticeShell (D : UnramifiedQuadraticDVR) {d : ℕ} (hd : 1 ≤ d) :
    Fintype.card (D.HermitianLatticeShell d) = (D.residueCard + 1) * D.residueCard ^ (d - 1) := by
  rw [Fintype.card_congr (Equiv.ofInjective (D.hermitianLatticeAt d)
    (D.hermitianLatticeAt_injective d)).symm]
  exact D.card_quadAlg_norm_eq_unit_mod_pow d hd 1

end UnramifiedQuadraticDVR

/-- Exact count of self-dual lattices fixed by `γ = diag(γ₁, γ₂)` with `v(γ₁ - γ₂) = m`. -/
def u11EvenOrbitCount (q m : ℕ) : ℕ :=
  1 + ∑ k ∈ Finset.Icc 1 (m / 2), (q + 1) * q ^ (2 * k - 1)

theorem u11EvenOrbitCount_def (q m : ℕ) :
    u11EvenOrbitCount q m = 1 + ∑ k ∈ Finset.Icc 1 (m / 2), (q + 1) * q ^ (2 * k - 1) := by rfl

/-- Exact count of `ϖ`-modular lattices fixed by `γ = diag(γ₁, γ₂)` with `v(γ₁ - γ₂) = m`. -/
def u11OddOrbitCount (q m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range ((m + 1) / 2), (q + 1) * q ^ (2 * k)

theorem u11OddOrbitCount_def (q m : ℕ) :
    u11OddOrbitCount q m = ∑ k ∈ Finset.range ((m + 1) / 2), (q + 1) * q ^ (2 * k) := by rfl

/-- Exact cardinality of self-dual lattices fixed by `diagUnitaryGL D γ₁ γ₂`. -/
theorem card_selfDualFixed (D : UnramifiedQuadraticDVR)
    (γ₁ γ₂ : D.quadRing) (h₁ : γ₁.norm = 1) (h₂ : γ₂.norm = 1) {m : ℕ}
    (hm : Associated (γ₁ - γ₂) (D.ϖQuad ^ m))
    [Fintype (D.SelfDualFixed (D.diagUnitaryGL γ₁ γ₂ h₁ h₂))] :
    Fintype.card (D.SelfDualFixed (D.diagUnitaryGL γ₁ γ₂ h₁ h₂)) =
      u11EvenOrbitCount D.residueCard m := by
  rw [← Fintype.card_congr (D.selfDualFixedEquiv γ₁ γ₂ h₁ h₂ hm), Fintype.card_sum,
    Fintype.card_unit, Fintype.card_sigma, u11EvenOrbitCount]
  congr 1
  calc ∑ k : Fin (m / 2), Fintype.card {u : D.quadModPow (2 * (k.1 + 1)) // u.norm = 1}
      = ∑ k : Fin (m / 2), (D.residueCard + 1) * D.residueCard ^ (2 * (k.1 + 1) - 1) :=
        Finset.sum_congr rfl fun k _ ↦ D.card_quadAlg_norm_eq_unit_mod_pow _ (by omega) 1
    _ = ∑ k ∈ Finset.range (m / 2), (D.residueCard + 1) * D.residueCard ^ (2 * (k + 1) - 1) :=
        Fin.sum_univ_eq_sum_range (fun k ↦ (D.residueCard + 1) * D.residueCard ^ (2 * (k + 1) - 1))
          (m / 2)
    _ = ∑ k ∈ Finset.Icc 1 (m / 2), (D.residueCard + 1) * D.residueCard ^ (2 * k - 1) :=
        Finset.sum_nbij (· + 1) (fun a ha ↦ Finset.mem_Icc.mpr ⟨by omega, by
            have := Finset.mem_range.mp ha; omega⟩)
          (fun _ _ _ _ h ↦ Nat.succ.inj h)
          (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hb; omega),
            by dsimp only; have := Finset.mem_Icc.mp hb; omega⟩) (fun _ _ ↦ rfl)

/-- Exact cardinality of `ϖ`-modular lattices fixed by `diagUnitaryGL D γ₁ γ₂`. -/
theorem card_piModularFixed (D : UnramifiedQuadraticDVR)
    (γ₁ γ₂ : D.quadRing) (h₁ : γ₁.norm = 1) (h₂ : γ₂.norm = 1) {m : ℕ}
    (hm : Associated (γ₁ - γ₂) (D.ϖQuad ^ m))
    [Fintype (D.PiModularFixed (D.diagUnitaryGL γ₁ γ₂ h₁ h₂))] :
    Fintype.card (D.PiModularFixed (D.diagUnitaryGL γ₁ γ₂ h₁ h₂)) =
      u11OddOrbitCount D.residueCard m := by
  rw [← Fintype.card_congr (D.piModularFixedEquiv γ₁ γ₂ h₁ h₂ hm), Fintype.card_sigma,
    u11OddOrbitCount]
  calc ∑ k : Fin ((m + 1) / 2), Fintype.card {u : D.quadModPow (2 * k.1 + 1) // u.norm = 1}
      = ∑ k : Fin ((m + 1) / 2), (D.residueCard + 1) * D.residueCard ^ (2 * k.1) :=
        Finset.sum_congr rfl fun k _ ↦ by
          simpa using D.card_quadAlg_norm_eq_unit_mod_pow (2 * k.1 + 1) (by omega) 1
    _ = ∑ k ∈ Finset.range ((m + 1) / 2), (D.residueCard + 1) * D.residueCard ^ (2 * k) :=
        Fin.sum_univ_eq_sum_range (fun k ↦ (D.residueCard + 1) * D.residueCard ^ (2 * k))
          ((m + 1) / 2)

/-- **Exact alternating telescoping theorem** for the `κ`-orbital integral of the unit element on
the Bruhat–Tits tree of `U(1, 1)`. -/
theorem u11_kappa_orbit_count_unit (q m : ℕ) :
    (u11EvenOrbitCount q m : ℚ) - (u11OddOrbitCount q m : ℚ) = (-1 : ℚ) ^ m * (q : ℚ) ^ m := by
  induction m with
  | zero => simp [u11EvenOrbitCount, u11OddOrbitCount]
  | succ m ih =>
    rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have heven : u11EvenOrbitCount q (j + j + 1) = u11EvenOrbitCount q (j + j) := by
        simp [u11EvenOrbitCount, show (j + j + 1) / 2 = j by omega, show (j + j) / 2 = j by omega]
      have hodd : u11OddOrbitCount q (j + j + 1) =
          u11OddOrbitCount q (j + j) + (q + 1) * q ^ (2 * j) := by
        simp only [u11OddOrbitCount, show (j + j + 1 + 1) / 2 = j + 1 by omega,
          show (j + j + 1) / 2 = j by omega, Finset.sum_range_succ]
      rw [heven, hodd, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
      have hsign : (-1 : ℚ) ^ (j + j) = 1 := by rw [← two_mul, pow_mul]; norm_num
      rw [sub_add_eq_sub_sub, ih, hsign, one_mul, pow_succ, pow_succ, hsign,
        show 2 * j = j + j by omega]; ring
    · have hodd : u11OddOrbitCount q (2 * j + 1 + 1) = u11OddOrbitCount q (2 * j + 1) := by
        simp [u11OddOrbitCount, show (2 * j + 1 + 1 + 1) / 2 = j + 1 by omega,
          show (2 * j + 1 + 1) / 2 = j + 1 by omega]
      have heven : u11EvenOrbitCount q (2 * j + 1 + 1) =
          u11EvenOrbitCount q (2 * j + 1) + (q + 1) * q ^ (2 * j + 1) := by
        simp only [u11EvenOrbitCount, show (2 * j + 1 + 1) / 2 = j + 1 by omega,
          show (2 * j + 1) / 2 = j by omega]
        rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), show 2 * (j + 1) - 1 = 2 * j + 1 by omega]; ring
      rw [heven, hodd, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
      have hsign : (-1 : ℚ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [add_sub_right_comm, ih, hsign, pow_succ, pow_succ, hsign]; ring

/-- The unramified transfer factor `Δ(γ_H, γ) = (-1)^m * q^(-m)` for `U(1) × U(1) → U(1, 1)`. -/
def u11TransferFactor (q : ℚ) (m : ℕ) : ℚ := (-1 : ℚ) ^ m * q⁻¹ ^ m

theorem u11TransferFactor_def (q : ℚ) (m : ℕ) :
    u11TransferFactor q m = (-1 : ℚ) ^ m * q⁻¹ ^ m := by rfl

/-- **Unconditional Unit Endoscopic Fundamental Lemma** for `U(1) × U(1) → U(1, 1)`. -/
theorem u11_endoscopic_fundamental_lemma_unit (q m : ℕ) (hq : (q : ℚ) ≠ 0) :
    u11TransferFactor q m * ((u11EvenOrbitCount q m : ℚ) - (u11OddOrbitCount q m : ℚ)) = 1 := by
  rw [u11_kappa_orbit_count_unit, u11TransferFactor]
  calc (-1 : ℚ) ^ m * (q : ℚ)⁻¹ ^ m * ((-1 : ℚ) ^ m * (q : ℚ) ^ m)
      = ((-1 : ℚ) * (-1 : ℚ)) ^ m * ((q : ℚ)⁻¹ * (q : ℚ)) ^ m := by rw [mul_pow, mul_pow]; ring
    _ = 1 := by rw [inv_mul_cancel₀ hq]; norm_num

/-- Lattice-level formulation of the unconditional unit endoscopic fundamental lemma for
`U(1) × U(1) → U(1, 1)`. -/
theorem u11_endoscopic_fundamental_lemma_unit_lattice (D : UnramifiedQuadraticDVR)
    (γ₁ γ₂ : D.quadRing) (h₁ : γ₁.norm = 1) (h₂ : γ₂.norm = 1) {m : ℕ}
    (hm : Associated (γ₁ - γ₂) (D.ϖQuad ^ m))
    [Fintype (D.SelfDualFixed (D.diagUnitaryGL γ₁ γ₂ h₁ h₂))]
    [Fintype (D.PiModularFixed (D.diagUnitaryGL γ₁ γ₂ h₁ h₂))] :
    u11TransferFactor D.residueCard m *
        ((Fintype.card (D.SelfDualFixed (D.diagUnitaryGL γ₁ γ₂ h₁ h₂)) : ℚ) -
          (Fintype.card (D.PiModularFixed (D.diagUnitaryGL γ₁ γ₂ h₁ h₂)) : ℚ)) = 1 := by
  rw [card_selfDualFixed D γ₁ γ₂ h₁ h₂ hm, card_piModularFixed D γ₁ γ₂ h₁ h₂ hm]
  exact u11_endoscopic_fundamental_lemma_unit D.residueCard m
    (Nat.cast_ne_zero.mpr D.residueCard_ne_zero)

/-- **Unconditional Spherical Hecke Algebraic Identity** for `U(1) × U(1) → U(1, 1)`:
multiplying `(-1)^{m + r} (q + 1) q^{m + r - 1}` by `u11TransferFactor q m` yields
`(-1)^r (q + 1) q^{r - 1}` for every `r ≥ 1`. -/
theorem u11_endoscopic_fundamental_lemma_hecke (q m r : ℕ) (hr : 1 ≤ r) (hq : (q : ℚ) ≠ 0) :
    u11TransferFactor q m *
        ((-1 : ℚ) ^ (m + r) * ((q : ℚ) + 1) * (q : ℚ) ^ (m + r - 1)) =
      (-1 : ℚ) ^ r * ((q : ℚ) + 1) * (q : ℚ) ^ (r - 1) := by
  rw [u11TransferFactor, show m + r - 1 = m + (r - 1) by omega, pow_add, pow_add]
  have h1 : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by rw [← mul_pow]; norm_num
  have h2 : (q : ℚ)⁻¹ ^ m * (q : ℚ) ^ m = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq, one_pow]
  calc (-1 : ℚ) ^ m * (q : ℚ)⁻¹ ^ m *
        ((-1 : ℚ) ^ m * (-1 : ℚ) ^ r * ((q : ℚ) + 1) * ((q : ℚ) ^ m * (q : ℚ) ^ (r - 1)))
      = ((-1 : ℚ) ^ m * (-1 : ℚ) ^ m) * ((q : ℚ)⁻¹ ^ m * (q : ℚ) ^ m) *
          ((-1 : ℚ) ^ r * ((q : ℚ) + 1) * (q : ℚ) ^ (r - 1)) := by ring
    _ = (-1 : ℚ) ^ r * ((q : ℚ) + 1) * (q : ℚ) ^ (r - 1) := by rw [h1, h2, one_mul, one_mul]

namespace UnramifiedQuadraticDVR

/-- Intrinsic Bruhat–Tits relative-position predicate for the spherical Hecke operator `T_r` on
`U(1, 1)`: for `r = 0`, `γ • L = L`; for `r ≥ 1`, `ϖ^r (γ • L) ⊆ L` and `ϖ^{r - 1} (γ • L) ⊄ L`,
characterizing the Cartan double-coset relative position `inv(L, γ • L) = (r, -r)`. -/
def IsHeckePos (D : UnramifiedQuadraticDVR) (γ : GL (Fin 2) D.quadField) :
    ℕ → BruhatTits.FullRankLattice D.quadRing D.quadField 2 → Prop
  | 0, L => γ • L = L
  | r + 1, L =>
      (GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ (r + 1)) * γ) • L ≤ L ∧
      ¬ ((GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ r) * γ) • L ≤ L)

/-- Unfolding lemma for `IsHeckePos` at `r = 0`. -/
@[simp] theorem isHeckePos_zero (D : UnramifiedQuadraticDVR) (γ : GL (Fin 2) D.quadField)
    (L : BruhatTits.FullRankLattice D.quadRing D.quadField 2) :
    D.IsHeckePos γ 0 L ↔ γ • L = L := Iff.rfl

/-- Unfolding lemma for `IsHeckePos` at `r + 1`. -/
@[simp] theorem isHeckePos_succ (D : UnramifiedQuadraticDVR) (γ : GL (Fin 2) D.quadField)
    (r : ℕ) (L : BruhatTits.FullRankLattice D.quadRing D.quadField 2) :
    D.IsHeckePos γ (r + 1) L ↔
      (GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ (r + 1)) * γ) • L ≤ L ∧
      ¬ ((GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ r) * γ) • L ≤ L) := Iff.rfl

/-- Self-dual lattices `L` in Bruhat–Tits relative position `T_r` with respect to `γ`. -/
abbrev SelfDualHecke (D : UnramifiedQuadraticDVR) (γ : GL (Fin 2) D.quadField) (r : ℕ) :=
  {L : BruhatTits.FullRankLattice D.quadRing D.quadField 2 //
    D.IsSelfDualLat L ∧ D.IsHeckePos γ r L}

/-- `ϖ`-modular lattices `L` in Bruhat–Tits relative position `T_r` with respect to `γ`. -/
abbrev PiModularHecke (D : UnramifiedQuadraticDVR) (γ : GL (Fin 2) D.quadField) (r : ℕ) :=
  {L : BruhatTits.FullRankLattice D.quadRing D.quadField 2 //
    D.IsPiModularLat L ∧ D.IsHeckePos γ r L}

private theorem coe_scalar_pow (D : UnramifiedQuadraticDVR) (k : ℕ) :
    (GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ k) : Matrix (Fin 2) (Fin 2) D.quadField) =
      Matrix.diagonal (fun _ ↦ (D.ϖUnit : D.quadField) ^ k) := by
  change Matrix.diagonal (fun _ ↦ ((D.ϖUnit ^ k : D.quadFieldˣ) : D.quadField)) = _
  simp only [Units.val_pow_eq_pow_val]

private theorem scalar_pow_comm (D : UnramifiedQuadraticDVR) (k : ℕ) (g : GL (Fin 2) D.quadField) :
    GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ k) * g =
      g * GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ k) := by
  apply Units.ext
  rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul, D.coe_scalar_pow k]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_mul,
      add_zero, zero_add]; ring)

/-- For every `k : ℕ`, `ϖ^k diag(γ₁, γ₂)` maps the standard lattice `O_E²` into itself. -/
theorem scalar_mul_diagUnitaryGL_smul_stdLattice_le (D : UnramifiedQuadraticDVR)
    (γ₁ γ₂ : D.quadRing) (h₁ : γ₁.norm = 1) (h₂ : γ₂.norm = 1) (k : ℕ) :
    (GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ k) * D.diagUnitaryGL γ₁ γ₂ h₁ h₂) •
        BruhatTits.stdLattice D.quadRing D.quadField 2 ≤
      BruhatTits.stdLattice D.quadRing D.quadField 2 := by
  rw [BruhatTits.smul_stdLattice_le_stdLattice_iff]
  intro i j
  rw [GeneralLinearGroup.coe_mul, D.coe_scalar_pow k, D.coe_diagUnitaryGL]
  fin_cases i <;> fin_cases j
  · refine ⟨D.ϖQuad ^ k * γ₁, ?_⟩
    simp [Matrix.mul_apply, Fin.sum_univ_two, map_mul, map_pow, ← coe_ϖUnit]
  · exact ⟨0, by simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨0, by simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  · refine ⟨D.ϖQuad ^ k * γ₂, ?_⟩
    simp [Matrix.mul_apply, Fin.sum_univ_two, map_mul, map_pow, ← coe_ϖUnit]

/-- The standard lattice is never at positive Hecke distance `r + 1` from `diag(γ₁, γ₂)`. -/
theorem not_isHeckePos_succ_stdLattice (D : UnramifiedQuadraticDVR)
    (γ₁ γ₂ : D.quadRing) (h₁ : γ₁.norm = 1) (h₂ : γ₂.norm = 1) (r : ℕ) :
    ¬ D.IsHeckePos (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) (r + 1)
        (BruhatTits.stdLattice D.quadRing D.quadField 2) := fun h ↦
  h.2 (D.scalar_mul_diagUnitaryGL_smul_stdLattice_le γ₁ γ₂ h₁ h₂ r)

/-- Exact inclusion criterion on the distance-`d` shell (`d ≥ 1`):
`(ϖ^k diag(γ₁, γ₂)) • L_{d, u} ≤ L_{d, u} ↔ d ≤ m + k`. -/
theorem scalar_mul_diagUnitaryGL_smul_hermitianLatticeAt_le_iff (D : UnramifiedQuadraticDVR)
    (γ₁ γ₂ : D.quadRing) (h₁ : γ₁.norm = 1) (h₂ : γ₂.norm = 1) {m d : ℕ} (hd : 1 ≤ d)
    (hm : Associated (γ₁ - γ₂) (D.ϖQuad ^ m)) (u : {u : D.quadModPow d // u.norm = 1}) (k : ℕ) :
    (GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ k) * D.diagUnitaryGL γ₁ γ₂ h₁ h₂) •
        D.hermitianLatticeAt d u ≤ D.hermitianLatticeAt d u ↔
      d ≤ m + k := by
  have hϖ := D.ϖUnit.ne_zero
  let r : ℤ := -((d / 2 : ℕ) : ℤ); let s : ℤ := (((d + 1) / 2 : ℕ) : ℤ)
  have hsr : s - r = d := by omega
  let w := (D.quadToModPow_surjective d u.1).choose
  have hw : IsUnit w := D.isUnit_of_quadToModPow_norm_one hd
    (by rw [(D.quadToModPow_surjective d u.1).choose_spec]; exact u.2)
  let g := D.lowerTriGL r s ((D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField w)
  let Q := g⁻¹ * D.diagUnitaryGL γ₁ γ₂ h₁ h₂ * g
  let Qk := GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ k) * Q
  have hle_iff : (GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ k) * D.diagUnitaryGL γ₁ γ₂ h₁ h₂) •
      D.hermitianLatticeAt d u ≤ D.hermitianLatticeAt d u ↔
      Qk • BruhatTits.stdLattice D.quadRing D.quadField 2 ≤
        BruhatTits.stdLattice D.quadRing D.quadField 2 := by
    change (GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ k) * D.diagUnitaryGL γ₁ γ₂ h₁ h₂) •
        (g • BruhatTits.stdLattice D.quadRing D.quadField 2) ≤
        g • BruhatTits.stdLattice D.quadRing D.quadField 2 ↔ _
    rw [← BruhatTits.smul_fullRankLattice_le_iff g⁻¹, inv_smul_smul, ← mul_smul, ← mul_smul]
    have hmul : g⁻¹ * (GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ k) *
        D.diagUnitaryGL γ₁ γ₂ h₁ h₂) * g = Qk := by
      simp only [Qk, Q, ← mul_assoc]
      rw [← D.scalar_pow_comm k g⁻¹]
    rw [hmul]
  rw [hle_iff, BruhatTits.smul_stdLattice_le_stdLattice_iff]
  have hQ_val : Q.1 =
      Matrix.of ![![algebraMap D.quadRing D.quadField γ₁, 0],
        ![(D.ϖUnit : D.quadField) ^ (r - s) * algebraMap D.quadRing D.quadField (w * (γ₂ - γ₁)),
          algebraMap D.quadRing D.quadField γ₂]] := by
    refine Matrix.ext fun i j ↦ ?_
    rw [show Q.1 = (g⁻¹ : GL (Fin 2) D.quadField).1 * (D.diagUnitaryGL γ₁ γ₂ h₁ h₂).1 * g.1 by rfl,
      coe_inv_lowerTriGL, coe_lowerTriGL]
    fin_cases i <;> fin_cases j <;>
      simp only [diagUnitaryGL, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero,
        zero_mul, add_zero, zero_add, map_mul, map_sub]
    · rw [mul_comm _ ((D.ϖUnit : D.quadField) ^ r), ← mul_assoc, ← zpow_add₀ hϖ, add_neg_cancel,
        zpow_zero, one_mul]
    · rw [show -((D.ϖUnit : D.quadField) ^ (-r - s) *
            ((D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField w)) *
            algebraMap D.quadRing D.quadField γ₁ * (D.ϖUnit : D.quadField) ^ r =
          -((D.ϖUnit : D.quadField) ^ (r - s) * (algebraMap D.quadRing D.quadField w *
            algebraMap D.quadRing D.quadField γ₁)) by
          rw [neg_mul, neg_mul]; congr 1
          calc (D.ϖUnit : D.quadField) ^ (-r - s) *
                ((D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField w) *
                algebraMap D.quadRing D.quadField γ₁ * (D.ϖUnit : D.quadField) ^ r
              = ((D.ϖUnit : D.quadField) ^ (-r - s) * (D.ϖUnit : D.quadField) ^ r *
                (D.ϖUnit : D.quadField) ^ r) * (algebraMap D.quadRing D.quadField w *
                algebraMap D.quadRing D.quadField γ₁) := by ring
            _ = _ := by rw [← zpow_add₀ hϖ, ← zpow_add₀ hϖ, show -r - s + r + r = r - s by ring],
        show (D.ϖUnit : D.quadField) ^ (-s) * algebraMap D.quadRing D.quadField γ₂ *
            ((D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField w) =
          (D.ϖUnit : D.quadField) ^ (r - s) * (algebraMap D.quadRing D.quadField w *
            algebraMap D.quadRing D.quadField γ₂) by
          calc (D.ϖUnit : D.quadField) ^ (-s) * algebraMap D.quadRing D.quadField γ₂ *
                ((D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField w)
              = ((D.ϖUnit : D.quadField) ^ (-s) * (D.ϖUnit : D.quadField) ^ r) *
                (algebraMap D.quadRing D.quadField w * algebraMap D.quadRing D.quadField γ₂) := by
                ring
            _ = _ := by rw [← zpow_add₀ hϖ, show -s + r = r - s by ring]]; ring
    · rw [mul_comm _ ((D.ϖUnit : D.quadField) ^ s), ← mul_assoc, ← zpow_add₀ hϖ, add_neg_cancel,
        zpow_zero, one_mul]
  have hQk_val : Qk.1 =
      Matrix.of ![![(D.ϖUnit : D.quadField) ^ k * algebraMap D.quadRing D.quadField γ₁, 0],
        ![(D.ϖUnit : D.quadField) ^ ((k : ℤ) - d) *
            algebraMap D.quadRing D.quadField (w * (γ₂ - γ₁)),
          (D.ϖUnit : D.quadField) ^ k * algebraMap D.quadRing D.quadField γ₂]] := by
    refine Matrix.ext fun i j ↦ ?_
    rw [show Qk.1 = (GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ k) :
        Matrix (Fin 2) (Fin 2) D.quadField) * Q.1 from rfl, D.coe_scalar_pow k, hQ_val]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_mul, add_zero, zero_add]
    rw [← zpow_natCast, ← mul_assoc, ← zpow_add₀ hϖ, show (k : ℤ) + (r - s) = (k : ℤ) - d by omega]
  constructor
  · intro hQk
    by_cases hdk : d ≤ k
    · omega
    · rcases hQk 1 0 with ⟨q, hq⟩
      rw [hQk_val] at hq
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hq
      have hdiv : D.ϖQuad ^ (d - k) * q = w * (γ₂ - γ₁) := D.algebraMap_quad_injective (by
        rw [map_mul, map_pow, ← coe_ϖUnit, hq, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hϖ,
          show ((d - k : ℕ) : ℤ) + ((k : ℤ) - d) = 0 by omega, zpow_zero, one_mul])
      have hle : d - k ≤ m := by
        refine (D.dvd_ϖQuad_pow_iff_le hm).mp ?_
        rcases hw with ⟨u_w, hu_w⟩; rw [← hu_w] at hdiv
        refine ⟨-(((u_w⁻¹ : D.quadRingˣ) : D.quadRing) * q), ?_⟩
        have h' := congrArg (fun x ↦ -(((u_w⁻¹ : D.quadRingˣ) : D.quadRing) * x)) hdiv
        rw [← mul_assoc ((u_w⁻¹ : D.quadRingˣ) : D.quadRing) (u_w : D.quadRing),
          Units.inv_mul, one_mul, neg_sub] at h'
        rw [← h']; ring
      omega
  · intro hle i j
    rw [hQk_val]
    fin_cases i <;> fin_cases j
    · exact ⟨D.ϖQuad ^ k * γ₁, by rw [map_mul, map_pow, ← coe_ϖUnit]; rfl⟩
    · exact ⟨0, map_zero _⟩
    · by_cases hdk : d ≤ k
      · refine ⟨D.ϖQuad ^ (k - d) * (w * (γ₂ - γ₁)), ?_⟩
        change algebraMap D.quadRing D.quadField (D.ϖQuad ^ (k - d) * (w * (γ₂ - γ₁))) =
          (D.ϖUnit : D.quadField) ^ ((k : ℤ) - d) *
            algebraMap D.quadRing D.quadField (w * (γ₂ - γ₁))
        rw [map_mul, map_pow, ← coe_ϖUnit, ← zpow_natCast,
          show ((k - d : ℕ) : ℤ) = (k : ℤ) - d by omega]
      · rcases (D.dvd_ϖQuad_pow_iff_le hm).mpr (show d - k ≤ m by omega) with ⟨q, hq⟩
        refine ⟨-(w * q), ?_⟩
        change algebraMap D.quadRing D.quadField (-(w * q)) =
          (D.ϖUnit : D.quadField) ^ ((k : ℤ) - d) *
            algebraMap D.quadRing D.quadField (w * (γ₂ - γ₁))
        have hsub : w * (γ₂ - γ₁) = D.ϖQuad ^ (d - k) * (-(w * q)) := by
          rw [show γ₂ - γ₁ = -(γ₁ - γ₂) by ring, hq]; ring
        rw [hsub, map_mul, map_pow, ← coe_ϖUnit, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hϖ,
          show (k : ℤ) - d + ((d - k : ℕ) : ℤ) = 0 by omega, zpow_zero, one_mul]
    · exact ⟨D.ϖQuad ^ k * γ₂, by rw [map_mul, map_pow, ← coe_ϖUnit]; rfl⟩

/-- Exact shell characterization of positive Hecke position `T_{r + 1}` on `hermitianLatticeAt d u`:
`IsHeckePos (diag(γ₁, γ₂)) (r + 1) L_{d, u} ↔ d = m + (r + 1)`. -/
theorem isHeckePos_succ_hermitianLatticeAt_iff (D : UnramifiedQuadraticDVR)
    (γ₁ γ₂ : D.quadRing) (h₁ : γ₁.norm = 1) (h₂ : γ₂.norm = 1) {m d : ℕ} (hd : 1 ≤ d)
    (hm : Associated (γ₁ - γ₂) (D.ϖQuad ^ m)) (u : {u : D.quadModPow d // u.norm = 1}) (r : ℕ) :
    D.IsHeckePos (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) (r + 1) (D.hermitianLatticeAt d u) ↔
      d = m + (r + 1) := by
  rw [isHeckePos_succ, D.scalar_mul_diagUnitaryGL_smul_hermitianLatticeAt_le_iff γ₁ γ₂ h₁ h₂ hd hm
      u (r + 1),
    D.scalar_mul_diagUnitaryGL_smul_hermitianLatticeAt_le_iff γ₁ γ₂ h₁ h₂ hd hm u r]
  omega

/-- When `m + (r + 1)` is even, `SelfDualHecke γ (r + 1)` is in bijection with
`HermitianLatticeShell (m + (r + 1))`. -/
noncomputable def selfDualHeckeEquivOfEven (D : UnramifiedQuadraticDVR)
    (γ₁ γ₂ : D.quadRing) (h₁ : γ₁.norm = 1) (h₂ : γ₂.norm = 1) {m : ℕ}
    (hm : Associated (γ₁ - γ₂) (D.ϖQuad ^ m)) (r : ℕ) (heven : Even (m + (r + 1))) :
    D.HermitianLatticeShell (m + (r + 1)) ≃
      D.SelfDualHecke (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) (r + 1) := by
  have hmod : (m + (r + 1)) % 2 = 0 := Nat.even_iff.mp heven
  refine Equiv.ofBijective
    (fun x ↦ ⟨x.1, x.2.choose_spec ▸ D.hermitianLatticeAt_isSelfDual_of_even hmod x.2.choose,
      x.2.choose_spec ▸
        (D.isHeckePos_succ_hermitianLatticeAt_iff γ₁ γ₂ h₁ h₂ (by omega) hm x.2.choose r).mpr rfl⟩)
    ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun y : D.SelfDualHecke _ _ ↦ y.1) h), ?_⟩
  rintro ⟨L, hsd, hpos⟩
  rcases D.exists_eq_stdLattice_or_evenLattice_of_isSelfDual hsd with rfl | ⟨k, hk, u, rfl⟩
  · exact absurd hpos (D.not_isHeckePos_succ_stdLattice γ₁ γ₂ h₁ h₂ r)
  · have h2k : 2 * k = m + (r + 1) :=
      (D.isHeckePos_succ_hermitianLatticeAt_iff γ₁ γ₂ h₁ h₂ (by omega) hm u r).mp hpos
    refine ⟨⟨D.evenLattice k u, ?_⟩, Subtype.ext rfl⟩
    refine ⟨h2k ▸ u, ?_⟩
    rw [evenLattice]
    have hd : ∀ (d' : ℕ) (he : 2 * k = d'),
        D.hermitianLatticeAt d' (he ▸ u) = D.hermitianLatticeAt (2 * k) u := by
      rintro _ rfl; rfl
    exact hd (m + (r + 1)) h2k

/-- When `m + (r + 1)` is odd, `SelfDualHecke γ (r + 1)` is empty. -/
theorem selfDualHecke_isEmpty_of_odd (D : UnramifiedQuadraticDVR)
    (γ₁ γ₂ : D.quadRing) (h₁ : γ₁.norm = 1) (h₂ : γ₂.norm = 1) {m : ℕ}
    (hm : Associated (γ₁ - γ₂) (D.ϖQuad ^ m)) (r : ℕ) (hodd : Odd (m + (r + 1))) :
    IsEmpty (D.SelfDualHecke (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) (r + 1)) := by
  refine ⟨fun ⟨L, hsd, hpos⟩ ↦ ?_⟩
  rcases D.exists_eq_stdLattice_or_evenLattice_of_isSelfDual hsd with rfl | ⟨k, hk, u, rfl⟩
  · exact D.not_isHeckePos_succ_stdLattice γ₁ γ₂ h₁ h₂ r hpos
  · have h2k : 2 * k = m + (r + 1) :=
      (D.isHeckePos_succ_hermitianLatticeAt_iff γ₁ γ₂ h₁ h₂ (by omega) hm u r).mp hpos
    rcases hodd with ⟨j, hj⟩
    omega

/-- When `m + (r + 1)` is odd, `PiModularHecke γ (r + 1)` is in bijection with
`HermitianLatticeShell (m + (r + 1))`. -/
noncomputable def piModularHeckeEquivOfOdd (D : UnramifiedQuadraticDVR)
    (γ₁ γ₂ : D.quadRing) (h₁ : γ₁.norm = 1) (h₂ : γ₂.norm = 1) {m : ℕ}
    (hm : Associated (γ₁ - γ₂) (D.ϖQuad ^ m)) (r : ℕ) (hodd : Odd (m + (r + 1))) :
    D.HermitianLatticeShell (m + (r + 1)) ≃
      D.PiModularHecke (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) (r + 1) := by
  have hmod : (m + (r + 1)) % 2 ≠ 0 := by rcases hodd with ⟨j, hj⟩; omega
  refine Equiv.ofBijective
    (fun x ↦ ⟨x.1, x.2.choose_spec ▸ D.hermitianLatticeAt_isPiModular_of_odd hmod x.2.choose,
      x.2.choose_spec ▸
        (D.isHeckePos_succ_hermitianLatticeAt_iff γ₁ γ₂ h₁ h₂ (by omega) hm x.2.choose r).mpr rfl⟩)
    ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun y : D.PiModularHecke _ _ ↦ y.1) h), ?_⟩
  rintro ⟨L, hpm, hpos⟩
  rcases D.exists_eq_oddLattice_of_isPiModular hpm with ⟨k, u, rfl⟩
  have h2k : 2 * k + 1 = m + (r + 1) :=
    (D.isHeckePos_succ_hermitianLatticeAt_iff γ₁ γ₂ h₁ h₂ (by omega) hm u r).mp hpos
  refine ⟨⟨D.oddLattice k u, ?_⟩, Subtype.ext rfl⟩
  refine ⟨h2k ▸ u, ?_⟩
  rw [oddLattice]
  have hd : ∀ (d' : ℕ) (he : 2 * k + 1 = d'),
      D.hermitianLatticeAt d' (he ▸ u) = D.hermitianLatticeAt (2 * k + 1) u := by
    rintro _ rfl; rfl
  exact hd (m + (r + 1)) h2k

/-- When `m + (r + 1)` is even, `PiModularHecke γ (r + 1)` is empty. -/
theorem piModularHecke_isEmpty_of_even (D : UnramifiedQuadraticDVR)
    (γ₁ γ₂ : D.quadRing) (h₁ : γ₁.norm = 1) (h₂ : γ₂.norm = 1) {m : ℕ}
    (hm : Associated (γ₁ - γ₂) (D.ϖQuad ^ m)) (r : ℕ) (heven : Even (m + (r + 1))) :
    IsEmpty (D.PiModularHecke (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) (r + 1)) := by
  refine ⟨fun ⟨L, hpm, hpos⟩ ↦ ?_⟩
  rcases D.exists_eq_oddLattice_of_isPiModular hpm with ⟨k, u, rfl⟩
  have h2k : 2 * k + 1 = m + (r + 1) :=
    (D.isHeckePos_succ_hermitianLatticeAt_iff γ₁ γ₂ h₁ h₂ (by omega) hm u r).mp hpos
  rcases heven with ⟨j, hj⟩
  omega

end UnramifiedQuadraticDVR

/-- Exact signed lattice count for the spherical Hecke operator `T_{r + 1}` (`r : ℕ`):
`|SelfDualHecke γ (r + 1)| - |PiModularHecke γ (r + 1)| =
(-1)^{m + r + 1} |HermitianLatticeShell (m + r + 1)|`, derived directly from vertex parity on
the Bruhat–Tits tree. -/
theorem card_selfDualHecke_sub_piModularHecke_succ (D : UnramifiedQuadraticDVR)
    (γ₁ γ₂ : D.quadRing) (h₁ : γ₁.norm = 1) (h₂ : γ₂.norm = 1) {m : ℕ}
    (hm : Associated (γ₁ - γ₂) (D.ϖQuad ^ m)) (r : ℕ)
    [Fintype (D.SelfDualHecke (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) (r + 1))]
    [Fintype (D.PiModularHecke (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) (r + 1))] :
    (Fintype.card (D.SelfDualHecke (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) (r + 1)) : ℚ) -
        (Fintype.card (D.PiModularHecke (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) (r + 1)) : ℚ) =
      (-1 : ℚ) ^ (m + (r + 1)) * (Fintype.card (D.HermitianLatticeShell (m + (r + 1))) : ℚ) := by
  rcases Nat.even_or_odd (m + (r + 1)) with heven | hodd
  · have hsd : Fintype.card (D.SelfDualHecke (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) (r + 1)) =
        Fintype.card (D.HermitianLatticeShell (m + (r + 1))) :=
      (Fintype.card_congr (D.selfDualHeckeEquivOfEven γ₁ γ₂ h₁ h₂ hm r heven)).symm
    have hpm : Fintype.card (D.PiModularHecke (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) (r + 1)) = 0 :=
      @Fintype.card_eq_zero _ _ (D.piModularHecke_isEmpty_of_even γ₁ γ₂ h₁ h₂ hm r heven)
    rw [hsd, hpm, Nat.cast_zero, sub_zero, heven.neg_one_pow, one_mul]
  · have hsd : Fintype.card (D.SelfDualHecke (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) (r + 1)) = 0 :=
      @Fintype.card_eq_zero _ _ (D.selfDualHecke_isEmpty_of_odd γ₁ γ₂ h₁ h₂ hm r hodd)
    have hpm : Fintype.card (D.PiModularHecke (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) (r + 1)) =
        Fintype.card (D.HermitianLatticeShell (m + (r + 1))) :=
      (Fintype.card_congr (D.piModularHeckeEquivOfOdd γ₁ γ₂ h₁ h₂ hm r hodd)).symm
    rw [hsd, hpm, Nat.cast_zero, zero_sub, hodd.neg_one_pow, neg_one_mul]

/-- **Intrinsic Lattice-Level Unconditional Spherical Hecke Fundamental Lemma** for
`U(1) × U(1) → U(1, 1)`: for every `r : ℕ`, the transferred `κ`-orbital integral of `T_{r + 1}`
counted on `SelfDualHecke γ (r + 1)` and `PiModularHecke γ (r + 1)` equals
`(-1)^(r + 1) * (q + 1) * q^r`. -/
theorem u11_endoscopic_fundamental_lemma_hecke_lattice (D : UnramifiedQuadraticDVR)
    (γ₁ γ₂ : D.quadRing) (h₁ : γ₁.norm = 1) (h₂ : γ₂.norm = 1) {m : ℕ}
    (hm : Associated (γ₁ - γ₂) (D.ϖQuad ^ m)) (r : ℕ)
    [Fintype (D.SelfDualHecke (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) (r + 1))]
    [Fintype (D.PiModularHecke (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) (r + 1))] :
    u11TransferFactor D.residueCard m *
        ((Fintype.card (D.SelfDualHecke (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) (r + 1)) : ℚ) -
          (Fintype.card (D.PiModularHecke (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) (r + 1)) : ℚ)) =
      (-1 : ℚ) ^ (r + 1) * ((D.residueCard : ℚ) + 1) * (D.residueCard : ℚ) ^ r := by
  rw [card_selfDualHecke_sub_piModularHecke_succ D γ₁ γ₂ h₁ h₂ hm r,
    D.card_hermitianLatticeShell (by omega), Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_pow, ← mul_assoc ((-1 : ℚ) ^ (m + (r + 1)))]
  simpa using u11_endoscopic_fundamental_lemma_hecke D.residueCard m (r + 1) (Nat.succ_pos r)
    (Nat.cast_ne_zero.mpr D.residueCard_ne_zero)

end U11FundamentalLemma

end UnitaryEndoscopy
