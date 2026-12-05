module

public import PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.TopologicalEquivalence
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Topology.ComplexProjectiveSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Complex Projective Fermat Curves and Twisted Fermat Curve Automorphisms

Canonical complex-projective construction of plane Fermat curves
`{ [x : y : z] ∈ ℂP² | a x^k + b y^k + c z^k = 0 }`, their compactness, Hausdorffness,
nonemptiness, genus formula, Riemann--Hurwitz orbifold identity, the cube-root-twisted Fermat
curve `x^k + ζ y^k + ζ^2 z^k = 0` (`ζ = exp(2πi/3)`), and its explicit holomorphic and
anti-holomorphic automorphisms (`φ₁`, `φ₂`, `σ`, `δ`, `μ`, `κ`). All results are proved under
standard Lean axioms.

## Main declarations

- `ComplexFermatCurve.fermatForm`, `ComplexFermatCurve.fermatCurveSet`,
  `ComplexFermatCurve.FermatCurve`, `ComplexFermatCurve.mk`, `ComplexFermatCurve.mkVec`,
  `ComplexFermatCurve.mkVec_surjective`, `ComplexFermatCurve.isClosed_fermatCurveSet`,
  `ComplexFermatCurve.compactSpace_complexFermatCurve`,
  `ComplexFermatCurve.t2Space_complexFermatCurve`,
  `ComplexFermatCurve.nonempty_complexFermatCurve`.
- `ComplexFermatCurve.fermatGenus`, `ComplexFermatCurve.two_mul_fermatGenus`,
  `ComplexFermatCurve.fermatOrbifoldSignature`,
  `ComplexFermatCurve.satisfiesRiemannHurwitz_fermat`.
- `ComplexFermatCurve.cubeRootUnity`, `ComplexFermatCurve.twistedFermatCurve`.
- `ComplexFermatCurve.phi1`, `ComplexFermatCurve.phi2`, `ComplexFermatCurve.sigma`,
  `ComplexFermatCurve.delta`, `ComplexFermatCurve.mu`, `ComplexFermatCurve.kappa`, together with
  their action formulas on homogeneous coordinates (`*_apply_mkVec`, `*_symm_apply_mkVec`).
-/

public section

noncomputable section

open Filter Metric Set TauCeti Topology
open scoped Topology

namespace ComplexFermatCurve

/-! ### 1. Fermat Form, Projective Locus, and Carrier -/

/-- The homogeneous degree-`k` Fermat polynomial `a x^k + b y^k + c z^k` on `ℂ³`. -/
def fermatForm (a b c : ℂ) (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) : ℂ :=
  a * (v 0) ^ k + b * (v 1) ^ k + c * (v 2) ^ k

/-- Definitional unfolding of `fermatForm`. -/
theorem fermatForm_def (a b c : ℂ) (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) :
    fermatForm a b c k v = a * (v 0) ^ k + b * (v 1) ^ k + c * (v 2) ^ k := by rfl

/-- Evaluation of `fermatForm` on a vector in `ℂ³`. -/
@[simp, grind =]
theorem fermatForm_apply (a b c : ℂ) (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) :
    fermatForm a b c k v = a * (v 0) ^ k + b * (v 1) ^ k + c * (v 2) ^ k := by rfl

/-- Homogeneity of degree `k` of `fermatForm` under complex scalar multiplication. -/
theorem fermatForm_smul (a b c : ℂ) (k : ℕ) (t : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    fermatForm a b c k (t • v) = t ^ k * fermatForm a b c k v := by
  simp only [fermatForm_apply, PiLp.smul_apply, smul_eq_mul, mul_pow]
  ring

/-- Vanishing of `fermatForm` is invariant under the unit-circle action on the unit sphere. -/
theorem fermatForm_eq_zero_circle_smul (a b c : ℂ) (k : ℕ) (t : sphere (0 : ℂ) 1)
    (z : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) :
    (fermatForm a b c k ((t • z : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) :
        EuclideanSpace ℂ (Fin 3)) = 0) =
      (fermatForm a b c k (z : EuclideanSpace ℂ (Fin 3)) = 0) := by
  have ht : (t : ℂ) ≠ 0 := by
    intro h0
    have h1 : ‖(t : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 t.2
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  change (fermatForm a b c k ((t : ℂ) • (z : EuclideanSpace ℂ (Fin 3))) = 0) = _
  rw [fermatForm_smul, mul_eq_zero]
  exact propext (or_iff_right (pow_ne_zero k ht))

/-- The projective zero locus `{ [x : y : z] ∈ ℂP² | a x^k + b y^k + c z^k = 0 }`. -/
def fermatCurveSet (a b c : ℂ) (k : ℕ) : Set (ComplexProjectiveSpace 2) :=
  Set.ofPred (ComplexProjectiveSpace.lift 2 (fun z ↦ fermatForm a b c k (z : _) = 0)
    (fermatForm_eq_zero_circle_smul a b c k))

/-- Definitional unfolding of `fermatCurveSet`. -/
theorem fermatCurveSet_def (a b c : ℂ) (k : ℕ) :
    fermatCurveSet a b c k = Set.ofPred (ComplexProjectiveSpace.lift 2
      (fun z ↦ fermatForm a b c k (z : _) = 0)
      (fermatForm_eq_zero_circle_smul a b c k)) := by rfl

/-- Membership of `[z] ∈ ℂP²` in `fermatCurveSet a b c k`. -/
@[simp, grind =]
theorem mk_mem_fermatCurveSet_iff (a b c : ℂ) (k : ℕ)
    (z : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) :
    ComplexProjectiveSpace.mk 2 z ∈ fermatCurveSet a b c k ↔
      fermatForm a b c k (z : EuclideanSpace ℂ (Fin 3)) = 0 := by
  rw [fermatCurveSet_def, Set.mem_ofPred_eq, ComplexProjectiveSpace.lift_mk]

/-- The projective Fermat locus `fermatCurveSet a b c k` is closed in `ℂP²`. -/
theorem isClosed_fermatCurveSet (a b c : ℂ) (k : ℕ) : IsClosed (fermatCurveSet a b c k) := by
  rw [← (ComplexProjectiveSpace.isOpenQuotientMap_mk 2).isQuotientMap.isClosed_preimage]
  have hpre : ComplexProjectiveSpace.mk 2 ⁻¹' fermatCurveSet a b c k =
      {z : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1 | fermatForm a b c k (z : _) = 0} := by
    ext z
    exact mk_mem_fermatCurveSet_iff a b c k z
  rw [hpre]
  have hcont : Continuous (fun v : EuclideanSpace ℂ (Fin 3) ↦ fermatForm a b c k v) := by
    simp only [fermatForm_apply]
    have hp : ∀ i : Fin 3, Continuous (fun v : EuclideanSpace ℂ (Fin 3) ↦ v i) :=
      fun i ↦ (EuclideanSpace.proj (𝕜 := ℂ) i).continuous
    fun_prop
  exact isClosed_eq (hcont.comp continuous_subtype_val) continuous_const

/-- The projective Fermat locus `fermatCurveSet a b c k` is compact in `ℂP²`. -/
theorem isCompact_fermatCurveSet (a b c : ℂ) (k : ℕ) : IsCompact (fermatCurveSet a b c k) :=
  (isClosed_fermatCurveSet a b c k).isCompact

/-- The complex projective Fermat curve `a x^k + b y^k + c z^k = 0` as a subspace of `ℂP²`. -/
abbrev FermatCurve (a b c : ℂ) (k : ℕ) : Type :=
  { p : ComplexProjectiveSpace 2 // p ∈ fermatCurveSet a b c k }

/-- Every projective Fermat curve `FermatCurve a b c k` is compact. -/
theorem compactSpace_complexFermatCurve (a b c : ℂ) (k : ℕ) :
    CompactSpace (FermatCurve a b c k) :=
  isCompact_iff_compactSpace.mp (isCompact_fermatCurveSet a b c k)

/-- Every projective Fermat curve `FermatCurve a b c k` is Hausdorff. -/
theorem t2Space_complexFermatCurve (a b c : ℂ) (k : ℕ) :
    T2Space (FermatCurve a b c k) :=
  inferInstance

/-- Constructor of a point on `FermatCurve a b c k` from a unit vector in `S⁵ ⊂ ℂ³`. -/
def mk (a b c : ℂ) (k : ℕ) (z : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1)
    (hz : fermatForm a b c k (z : EuclideanSpace ℂ (Fin 3)) = 0) :
    FermatCurve a b c k :=
  ⟨ComplexProjectiveSpace.mk 2 z, (mk_mem_fermatCurveSet_iff a b c k z).2 hz⟩

/-- Definitional unfolding of `ComplexFermatCurve.mk`. -/
theorem mk_def (a b c : ℂ) (k : ℕ) (z : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1)
    (hz : fermatForm a b c k (z : EuclideanSpace ℂ (Fin 3)) = 0) :
    mk a b c k z hz =
      ⟨ComplexProjectiveSpace.mk 2 z, (mk_mem_fermatCurveSet_iff a b c k z).2 hz⟩ := by rfl

/-- Underlying projective point of `ComplexFermatCurve.mk`. -/
@[simp, grind =]
theorem val_mk (a b c : ℂ) (k : ℕ) (z : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1)
    (hz : fermatForm a b c k (z : EuclideanSpace ℂ (Fin 3)) = 0) :
    (mk a b c k z hz : ComplexProjectiveSpace 2) = ComplexProjectiveSpace.mk 2 z := by rfl

/-- Two unit vectors define the same point of `FermatCurve` iff they differ by a unit complex
scalar. -/
theorem mk_eq_mk_iff (a b c : ℂ) (k : ℕ)
    (z w : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1)
    (hz : fermatForm a b c k (z : EuclideanSpace ℂ (Fin 3)) = 0)
    (hw : fermatForm a b c k (w : EuclideanSpace ℂ (Fin 3)) = 0) :
    mk a b c k z hz = mk a b c k w hw ↔ ∃ t : sphere (0 : ℂ) 1, t • w = z := by
  rw [Subtype.ext_iff, val_mk, val_mk, ComplexProjectiveSpace.mk_eq_mk_iff]

/-- Every point of `FermatCurve a b c k` is represented by a null unit vector in `S⁵`. -/
theorem mk_surjective (a b c : ℂ) (k : ℕ) (p : FermatCurve a b c k) :
    ∃ (z : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1)
      (hz : fermatForm a b c k (z : EuclideanSpace ℂ (Fin 3)) = 0),
      mk a b c k z hz = p := by
  obtain ⟨z, hz⟩ := ComplexProjectiveSpace.mk_surjective 2 p.1
  have hq : fermatForm a b c k (z : EuclideanSpace ℂ (Fin 3)) = 0 :=
    (mk_mem_fermatCurveSet_iff a b c k z).1 (hz ▸ p.2)
  exact ⟨z, hq, Subtype.ext hz⟩

private def normalizeVec (v : EuclideanSpace ℂ (Fin 3)) (hv : v ≠ 0) :
    sphere (0 : EuclideanSpace ℂ (Fin 3)) 1 :=
  ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_of_nonneg
      (inv_nonneg.2 (norm_nonneg v)), inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩

private lemma fermatForm_normalizeVec (a b c : ℂ) (k : ℕ) (v : EuclideanSpace ℂ (Fin 3))
    (hv : v ≠ 0) (hf : fermatForm a b c k v = 0) :
    fermatForm a b c k (normalizeVec v hv : EuclideanSpace ℂ (Fin 3)) = 0 := by
  change fermatForm a b c k (((‖v‖⁻¹ : ℝ) : ℂ) • v) = 0
  rw [fermatForm_smul, hf, mul_zero]

/-- Constructor of a point on `FermatCurve a b c k` from any nonzero vector in `ℂ³` satisfying
the Fermat equation. -/
def mkVec (a b c : ℂ) (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) (hv : v ≠ 0)
    (hf : fermatForm a b c k v = 0) : FermatCurve a b c k :=
  mk a b c k (normalizeVec v hv) (fermatForm_normalizeVec a b c k v hv hf)

/-- Underlying projective point of `ComplexFermatCurve.mkVec`. -/
theorem val_mkVec (a b c : ℂ) (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) (hv : v ≠ 0)
    (hf : fermatForm a b c k v = 0) :
    (mkVec a b c k v hv hf : ComplexProjectiveSpace 2) =
      ComplexProjectiveSpace.mk 2 ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_of_nonneg
          (inv_nonneg.2 (norm_nonneg v)), inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩ := by
  rfl

/-- Two nonzero vectors represent the same point of `FermatCurve` iff they are nonzero complex
scalar multiples of one another. -/
theorem mkVec_eq_mkVec_iff (a b c : ℂ) (k : ℕ)
    (v w : EuclideanSpace ℂ (Fin 3)) (hv : v ≠ 0) (hw : w ≠ 0)
    (hfv : fermatForm a b c k v = 0) (hfw : fermatForm a b c k w = 0) :
    mkVec a b c k v hv hfv = mkVec a b c k w hw hfw ↔ ∃ t : ℂ, t ≠ 0 ∧ t • w = v := by
  rw [Subtype.ext_iff, val_mkVec, val_mkVec, ComplexProjectiveSpace.mk_eq_mk_iff]
  constructor
  · rintro ⟨u, hu⟩
    have hu_val : ((u : ℂ) * ((‖w‖⁻¹ : ℝ) : ℂ)) • w = ((‖v‖⁻¹ : ℝ) : ℂ) • v := by
      have h := congrArg Subtype.val hu
      simpa [smul_smul] using h
    have hv_norm : ((‖v‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)
    have hw_norm : ((‖w‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (inv_ne_zero (norm_ne_zero_iff.2 hw))
    have hu_ne : (u : ℂ) ≠ 0 := by
      intro h0
      have h1 : ‖(u : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    refine ⟨((‖v‖ : ℝ) : ℂ) * (u : ℂ) * ((‖w‖⁻¹ : ℝ) : ℂ),
      mul_ne_zero (mul_ne_zero hv_norm hu_ne) hw_norm, ?_⟩
    calc (((‖v‖ : ℝ) : ℂ) * (u : ℂ) * ((‖w‖⁻¹ : ℝ) : ℂ)) • w
        = ((‖v‖ : ℝ) : ℂ) • (((u : ℂ) * ((‖w‖⁻¹ : ℝ) : ℂ)) • w) := by
          rw [mul_assoc, smul_smul]
      _ = ((‖v‖ : ℝ) : ℂ) • (((‖v‖⁻¹ : ℝ) : ℂ) • v) := by rw [hu_val]
      _ = (((‖v‖ : ℝ) : ℂ) * ((‖v‖⁻¹ : ℝ) : ℂ)) • v := by rw [smul_smul]
      _ = v := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv),
            Complex.ofReal_one, one_smul]
  · rintro ⟨t, ht, rfl⟩
    let u : sphere (0 : ℂ) 1 := ⟨((‖t‖⁻¹ : ℝ) : ℂ) * t, by
      rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg t)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 ht)]⟩
    refine ⟨u, Subtype.ext ?_⟩
    change (((‖t‖⁻¹ : ℝ) : ℂ) * t) • (((‖w‖⁻¹ : ℝ) : ℂ) • w) =
      ((‖t • w‖⁻¹ : ℝ) : ℂ) • (t • w)
    rw [smul_smul, smul_smul, norm_smul, mul_inv, Complex.ofReal_mul]
    congr 1
    ring

/-- Projective invariance of `ComplexFermatCurve.mkVec` under nonzero scalar multiplication. -/
theorem mkVec_smul (a b c : ℂ) (k : ℕ) (t : ℂ) (ht : t ≠ 0)
    (v : EuclideanSpace ℂ (Fin 3)) (hv : v ≠ 0)
    (hf : fermatForm a b c k v = 0)
    (hft : fermatForm a b c k (t • v) = 0 := by rw [fermatForm_smul, hf, mul_zero]) :
    mkVec a b c k (t • v) (smul_ne_zero ht hv) hft = mkVec a b c k v hv hf :=
  (mkVec_eq_mkVec_iff a b c k (t • v) v (smul_ne_zero ht hv) hv hft hf).2 ⟨t, ht, rfl⟩

private def vec3 (x y z : ℂ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

private lemma vec3_apply_zero (x y z : ℂ) : vec3 x y z 0 = x := rfl

private lemma vec3_apply_one (x y z : ℂ) : vec3 x y z 1 = y := rfl

private lemma vec3_apply_two (x y z : ℂ) : vec3 x y z 2 = z := rfl

private lemma vec3_ext {u v : EuclideanSpace ℂ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i <;> assumption

private lemma mk_eq_mkVec (a b c : ℂ) (k : ℕ) (z : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1)
    (hz : fermatForm a b c k z.1 = 0) :
    mk a b c k z hz = mkVec a b c k z.1 (by
      intro h0
      have h1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1) hz := by
  apply Subtype.ext
  rw [val_mk, val_mkVec]
  congr 1
  apply Subtype.ext
  have h1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
  simp [h1]

/-- Every point of `FermatCurve a b c k` is represented by a nonzero null vector in `ℂ³`. -/
theorem mkVec_surjective (a b c : ℂ) (k : ℕ) (p : FermatCurve a b c k) :
    ∃ (v : EuclideanSpace ℂ (Fin 3)) (hv : v ≠ 0)
      (hf : fermatForm a b c k v = 0), mkVec a b c k v hv hf = p := by
  obtain ⟨z, hz, rfl⟩ := mk_surjective a b c k p
  have hv : z.1 ≠ 0 := by
    intro h0
    have h1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  exact ⟨z.1, hv, hz, (mk_eq_mkVec a b c k z hz).symm⟩

/-- Every plane Fermat curve of degree `k ≥ 1` is nonempty. -/
theorem nonempty_complexFermatCurve (a b c : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (FermatCurve a b c k) := by
  have hk0 : k ≠ 0 := by omega
  by_cases ha : a = 0
  · refine ⟨mkVec a b c k (vec3 1 0 0) ?_ ?_⟩
    · intro h
      have h0 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 0) h
      exact one_ne_zero h0
    · simp [fermatForm_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two, ha, zero_pow hk0]
  · by_cases hb : b = 0
    · refine ⟨mkVec a b c k (vec3 0 1 0) ?_ ?_⟩
      · intro h
        have h1 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 1) h
        exact one_ne_zero h1
      · simp [fermatForm_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two, hb, zero_pow hk0]
    · let w : ℂ := Complex.exp (Complex.log (-a / b) / (k : ℂ))
      have hwk : w ^ k = -a / b := by
        rw [← Complex.exp_nat_mul]
        have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk0
        rw [mul_div_cancel₀ _ hkC]
        exact Complex.exp_log (div_ne_zero (neg_ne_zero.2 ha) hb)
      refine ⟨mkVec a b c k (vec3 1 w 0) ?_ ?_⟩
      · intro h
        have h0 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 0) h
        exact one_ne_zero h0
      · simp only [fermatForm_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two, one_pow,
          mul_one, hwk, zero_pow hk0, mul_zero, add_zero]
        field_simp [hb]
        ring

/-! ### 2. Genus Formula and Riemann--Hurwitz Orbifold Identity -/

/-- The geometric genus `(k - 1)(k - 2) / 2` of a smooth plane curve of degree `k`. -/
def fermatGenus (k : ℕ) : ℕ :=
  (k - 1) * (k - 2) / 2

/-- Definitional unfolding of `fermatGenus`. -/
theorem fermatGenus_def (k : ℕ) : fermatGenus k = (k - 1) * (k - 2) / 2 := by rfl

/-- Genus of a degree-`1` Fermat line is `0`. -/
@[simp]
theorem fermatGenus_one : fermatGenus 1 = 0 := by rfl

/-- Genus of a degree-`2` Fermat conic is `0`. -/
@[simp]
theorem fermatGenus_two : fermatGenus 2 = 0 := by rfl

/-- Genus of a degree-`3` Fermat cubic is `1`. -/
@[simp]
theorem fermatGenus_three : fermatGenus 3 = 1 := by rfl

/-- Genus of a degree-`4` Fermat quartic is `3`. -/
@[simp]
theorem fermatGenus_four : fermatGenus 4 = 3 := by rfl

/-- Exact doubling formula `2 * fermatGenus k = (k - 1) * (k - 2)` for all `k : ℕ`. -/
theorem two_mul_fermatGenus (k : ℕ) : 2 * fermatGenus k = (k - 1) * (k - 2) := by
  rw [fermatGenus_def]
  have hdvd : 2 ∣ (k - 1) * (k - 2) := by
    rcases Nat.even_or_odd (k - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m * (k - 2), by rw [hm]; ring⟩
    · have hsub : k - 2 = 2 * m := by omega
      exact ⟨(k - 1) * m, by rw [hsub]; ring⟩
  exact Nat.mul_div_cancel' hdvd

/-- The spherical orbifold signature `(0; 3, k, 3)` associated with the `3k²`-element automorphism
group `⟨φ₁, φ₂, σ⟩` of the twisted Fermat curve of degree `k ≥ 2`. -/
def fermatOrbifoldSignature {k : ℕ} (hk : 2 ≤ k) :
    PaperLib.Analysis.Complex.RiemannSurface.OrbifoldSignature 3 :=
  PaperLib.Analysis.Complex.RiemannSurface.OrbifoldSignature.spherical ![3, k, 3] (by
    intro i
    fin_cases i <;> dsimp <;> omega)

/-- Definitional unfolding of `fermatOrbifoldSignature`. -/
theorem fermatOrbifoldSignature_def {k : ℕ} (hk : 2 ≤ k) :
    fermatOrbifoldSignature hk =
      PaperLib.Analysis.Complex.RiemannSurface.OrbifoldSignature.spherical ![3, k, 3] (by
        intro i
        fin_cases i <;> dsimp <;> omega) := by rfl

/-- The quotient genus of `fermatOrbifoldSignature` is `0`. -/
@[simp]
theorem fermatOrbifoldSignature_quotientGenus {k : ℕ} (hk : 2 ≤ k) :
    (fermatOrbifoldSignature hk).quotientGenus = 0 := by
  rw [fermatOrbifoldSignature_def,
    PaperLib.Analysis.Complex.RiemannSurface.OrbifoldSignature.spherical_quotientGenus]

/-- The branch orders of `fermatOrbifoldSignature` are `![3, k, 3]`. -/
@[simp]
theorem fermatOrbifoldSignature_branchOrders {k : ℕ} (hk : 2 ≤ k) :
    (fermatOrbifoldSignature hk).branchOrders = ![3, k, 3] := by
  rw [fermatOrbifoldSignature_def,
    PaperLib.Analysis.Complex.RiemannSurface.OrbifoldSignature.spherical_branchOrders]

/-- Riemann--Hurwitz orbifold identity linking `fermatGenus k` with group order `3k²` and
spherical signature `(3, k, 3)` for every `k ≥ 2`. -/
theorem satisfiesRiemannHurwitz_fermat {k : ℕ} (hk : 2 ≤ k) :
    PaperLib.Analysis.Complex.RiemannSurface.SatisfiesRiemannHurwitz
      (3 * k ^ 2) (fermatGenus k) (fermatOrbifoldSignature hk) := by
  rw [PaperLib.Analysis.Complex.RiemannSurface.satisfiesRiemannHurwitz_iff,
    fermatOrbifoldSignature_quotientGenus,
    fermatOrbifoldSignature_branchOrders, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Nat.cast_zero, mul_zero, zero_sub, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  have h2g : (2 : ℚ) * (fermatGenus k : ℚ) = ((k : ℚ) - 1) * ((k : ℚ) - 2) := by
    have hnat : (2 * fermatGenus k : ℕ) = (k - 1) * (k - 2) := two_mul_fermatGenus k
    have hq : ((2 * fermatGenus k : ℕ) : ℚ) = (((k - 1) * (k - 2) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    have hk1 : (1 : ℕ) ≤ k := by omega
    have hk2 : (2 : ℕ) ≤ k := hk
    push_cast [Nat.cast_sub hk1, Nat.cast_sub hk2] at hq
    exact hq
  rw [h2g]
  have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp [hkQ]
  ring

/-! ### 3. Cube Root of Unity and Twisted Fermat Curve -/

/-- The primitive cube root of unity `ζ = exp(2πi / 3)`. -/
def cubeRootUnity : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

/-- Definitional unfolding of `cubeRootUnity`. -/
theorem cubeRootUnity_def : cubeRootUnity = Complex.exp (2 * Real.pi * Complex.I / 3) := by rfl

/-- `cubeRootUnity ^ 3 = 1`. -/
@[simp]
theorem cubeRootUnity_pow_three : cubeRootUnity ^ 3 = 1 := by
  rw [cubeRootUnity_def, ← Complex.exp_nat_mul]
  have h : (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_two_pi_mul_I

/-- `cubeRootUnity ≠ 0`. -/
theorem cubeRootUnity_ne_zero : cubeRootUnity ≠ 0 := by
  rw [cubeRootUnity_def]
  exact Complex.exp_ne_zero _

/-- `cubeRootUnity ≠ 1`. -/
theorem cubeRootUnity_ne_one : cubeRootUnity ≠ 1 := by
  rw [cubeRootUnity_def]
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h1 : (1 / 3 : ℂ) * (2 * Real.pi * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [← hn]
    ring
  have h2 : (1 / 3 : ℂ) = (n : ℂ) := mul_right_cancel₀ hpi h1
  have h3 : (1 : ℂ) = 3 * (n : ℂ) := by
    calc (1 : ℂ) = 3 * (1 / 3 : ℂ) := by ring
      _ = 3 * (n : ℂ) := by rw [h2]
  have h4 : (1 : ℤ) = 3 * n := by exact_mod_cast h3
  omega

/-- Minimal polynomial identity `1 + ζ + ζ² = 0` for `ζ = cubeRootUnity`. -/
@[simp]
theorem one_add_cubeRootUnity_add_sq : 1 + cubeRootUnity + cubeRootUnity ^ 2 = 0 := by
  have hfac : (cubeRootUnity - 1) * (1 + cubeRootUnity + cubeRootUnity ^ 2) = 0 := by
    calc (cubeRootUnity - 1) * (1 + cubeRootUnity + cubeRootUnity ^ 2)
        = cubeRootUnity ^ 3 - 1 := by ring
      _ = 0 := by rw [cubeRootUnity_pow_three, sub_self]
  exact (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 cubeRootUnity_ne_one)

/-- `‖cubeRootUnity‖ = 1`. -/
@[simp]
theorem norm_cubeRootUnity : ‖cubeRootUnity‖ = 1 := by
  rw [cubeRootUnity_def]
  have h : 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi / 3)

/-- Complex conjugation sends `ζ` to `ζ²`. -/
@[simp]
theorem starRingEnd_cubeRootUnity : starRingEnd ℂ cubeRootUnity = cubeRootUnity ^ 2 := by
  rw [cubeRootUnity_def, ← Complex.exp_conj]
  have h1 : (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I / 3) =
      -(2 * (Real.pi : ℂ) * Complex.I / 3) := by
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [h1, ← Complex.exp_nat_mul]
  have h2 : -(2 * (Real.pi : ℂ) * Complex.I / 3) =
      ((2 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 3) - 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h2, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-- Complex conjugation sends `ζ²` to `ζ`. -/
@[simp]
theorem starRingEnd_cubeRootUnity_sq : starRingEnd ℂ (cubeRootUnity ^ 2) = cubeRootUnity := by
  rw [map_pow, starRingEnd_cubeRootUnity, ← pow_mul]
  calc cubeRootUnity ^ (2 * 2) = cubeRootUnity ^ 3 * cubeRootUnity := by ring
    _ = cubeRootUnity := by rw [cubeRootUnity_pow_three, one_mul]

/-- The symmetric cube-root-twisted Fermat curve `x^k + ζ y^k + ζ² z^k = 0` in `ℂP²`. -/
abbrev twistedFermatCurve (k : ℕ) : Type :=
  FermatCurve 1 cubeRootUnity (cubeRootUnity ^ 2) k

/-! ### 4. Explicit Automorphisms of the Twisted Fermat Curve -/

private lemma norm_vec3_sq (x y z : ℂ) :
    ‖vec3 x y z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two, add_assoc]

private lemma norm_eq_of_norm_sq_eq {u v : EuclideanSpace ℂ (Fin 3)}
    (h : ‖u‖ ^ 2 = ‖v‖ ^ 2) : ‖u‖ = ‖v‖ := by
  nlinarith [norm_nonneg u, norm_nonneg v]

private lemma continuous_vec3 {α : Type*} [TopologicalSpace α] {f g h : α → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun a ↦ vec3 (f a) (g a) (h a)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

private def mkSemiUnitaryMap {a b c : ℂ} {k : ℕ}
    (σ : ℂ →+* ℂ) (hσ_norm : ∀ t : ℂ, ‖σ t‖ = ‖t‖)
    (u : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (hu_norm : ∀ v, ‖u v‖ = ‖v‖)
    (hu_smul : ∀ (t : ℂ) (v : EuclideanSpace ℂ (Fin 3)), u (t • v) = σ t • u v)
    (hu_mem : ∀ v, fermatForm a b c k v = 0 → fermatForm a b c k (u v) = 0) :
    FermatCurve a b c k → FermatCurve a b c k :=
  fun p ↦
    ⟨ComplexProjectiveSpace.lift 2
      (fun z : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1 ↦
        ComplexProjectiveSpace.mk 2 ⟨u z.1, by
          rw [mem_sphere_zero_iff_norm, hu_norm, mem_sphere_zero_iff_norm.1 z.2]⟩)
      (fun t z ↦ by
        let t' : sphere (0 : ℂ) 1 := ⟨σ t.1, by
          rw [mem_sphere_zero_iff_norm, hσ_norm, mem_sphere_zero_iff_norm.1 t.2]⟩
        have heq : (⟨u ((t • z : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) :
              EuclideanSpace ℂ (Fin 3)), by
            rw [mem_sphere_zero_iff_norm, hu_norm, mem_sphere_zero_iff_norm.1 (t • z).2]⟩ :
              sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) =
            t' • ⟨u z.1, by
              rw [mem_sphere_zero_iff_norm, hu_norm, mem_sphere_zero_iff_norm.1 z.2]⟩ := by
          apply Subtype.ext
          exact hu_smul t.1 z.1
        rw [heq, ComplexProjectiveSpace.mk_smul])
      p.1,
    by
      obtain ⟨z, hz⟩ := ComplexProjectiveSpace.mk_surjective 2 p.1
      rw [← hz, ComplexProjectiveSpace.lift_mk, mk_mem_fermatCurveSet_iff]
      exact hu_mem z.1 ((mk_mem_fermatCurveSet_iff a b c k z).1 (hz ▸ p.2))⟩

private lemma continuous_mkSemiUnitaryMap {a b c : ℂ} {k : ℕ}
    (σ : ℂ →+* ℂ) (hσ_norm : ∀ t : ℂ, ‖σ t‖ = ‖t‖)
    (u : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (hu_cont : Continuous u)
    (hu_norm : ∀ v, ‖u v‖ = ‖v‖)
    (hu_smul : ∀ (t : ℂ) (v : EuclideanSpace ℂ (Fin 3)), u (t • v) = σ t • u v)
    (hu_mem : ∀ v, fermatForm a b c k v = 0 → fermatForm a b c k (u v) = 0) :
    Continuous (mkSemiUnitaryMap σ hσ_norm u hu_norm hu_smul hu_mem) := by
  refine continuous_induced_rng.2 ?_
  have hproj : Continuous (ComplexProjectiveSpace.lift 2
      (fun z : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1 ↦
        ComplexProjectiveSpace.mk 2 ⟨u z.1, by
          rw [mem_sphere_zero_iff_norm, hu_norm, mem_sphere_zero_iff_norm.1 z.2]⟩)
      (fun t z ↦ by
        let t' : sphere (0 : ℂ) 1 := ⟨σ t.1, by
          rw [mem_sphere_zero_iff_norm, hσ_norm, mem_sphere_zero_iff_norm.1 t.2]⟩
        have heq : (⟨u ((t • z : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) :
              EuclideanSpace ℂ (Fin 3)), by
            rw [mem_sphere_zero_iff_norm, hu_norm, mem_sphere_zero_iff_norm.1 (t • z).2]⟩ :
              sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) =
            t' • ⟨u z.1, by
              rw [mem_sphere_zero_iff_norm, hu_norm, mem_sphere_zero_iff_norm.1 z.2]⟩ := by
          apply Subtype.ext
          exact hu_smul t.1 z.1
        rw [heq, ComplexProjectiveSpace.mk_smul])) := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨z, rfl⟩ := ComplexProjectiveSpace.mk_surjective 2 x
    refine ComplexProjectiveSpace.continuousAt_lift 2 _ ?_
    exact ((ComplexProjectiveSpace.continuous_mk 2).comp
      ((hu_cont.comp continuous_subtype_val).subtype_mk _)).continuousAt
  exact hproj.comp continuous_subtype_val

private lemma val_mkSemiUnitaryMap_mk {a b c : ℂ} {k : ℕ}
    (σ : ℂ →+* ℂ) (hσ_norm : ∀ t : ℂ, ‖σ t‖ = ‖t‖)
    (u : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (hu_norm : ∀ v, ‖u v‖ = ‖v‖)
    (hu_smul : ∀ (t : ℂ) (v : EuclideanSpace ℂ (Fin 3)), u (t • v) = σ t • u v)
    (hu_mem : ∀ v, fermatForm a b c k v = 0 → fermatForm a b c k (u v) = 0)
    (z : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) (hz : fermatForm a b c k z.1 = 0) :
    (mkSemiUnitaryMap σ hσ_norm u hu_norm hu_smul hu_mem (mk a b c k z hz) :
        ComplexProjectiveSpace 2) =
      ComplexProjectiveSpace.mk 2 ⟨u z.1, by
        rw [mem_sphere_zero_iff_norm, hu_norm, mem_sphere_zero_iff_norm.1 z.2]⟩ := by
  change ComplexProjectiveSpace.lift 2 _ _ (ComplexProjectiveSpace.mk 2 z) = _
  rw [ComplexProjectiveSpace.lift_mk]

private lemma mkSemiUnitaryMap_mkVec {a b c : ℂ} {k : ℕ}
    (σ : ℂ →+* ℂ) (hσ_norm : ∀ t : ℂ, ‖σ t‖ = ‖t‖)
    (hσ_real : ∀ r : ℝ, σ (r : ℂ) = (r : ℂ))
    (u : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (hu_norm : ∀ v, ‖u v‖ = ‖v‖)
    (hu_smul : ∀ (t : ℂ) (v : EuclideanSpace ℂ (Fin 3)), u (t • v) = σ t • u v)
    (hu_mem : ∀ v, fermatForm a b c k v = 0 → fermatForm a b c k (u v) = 0)
    (v : EuclideanSpace ℂ (Fin 3)) (hv : v ≠ 0) (hf : fermatForm a b c k v = 0)
    (huv : u v ≠ 0 := by
      intro h0
      have h1 := hu_norm v
      rw [h0, norm_zero] at h1
      exact hv (norm_eq_zero.1 h1.symm)) :
    mkSemiUnitaryMap σ hσ_norm u hu_norm hu_smul hu_mem (mkVec a b c k v hv hf) =
      mkVec a b c k (u v) huv (hu_mem v hf) := by
  apply Subtype.ext
  unfold mkVec
  rw [val_mkSemiUnitaryMap_mk, val_mk]
  congr 1
  apply Subtype.ext
  change u (((‖v‖⁻¹ : ℝ) : ℂ) • v) = ((‖u v‖⁻¹ : ℝ) : ℂ) • u v
  rw [hu_smul, hσ_real, hu_norm]

private def mkSemiUnitaryHomeomorph {a b c : ℂ} {k : ℕ}
    (σ : ℂ →+* ℂ) (hσ_norm : ∀ t : ℂ, ‖σ t‖ = ‖t‖)
    (u uInv : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (hu_cont : Continuous u) (huInv_cont : Continuous uInv)
    (hu_norm : ∀ v, ‖u v‖ = ‖v‖) (huInv_norm : ∀ v, ‖uInv v‖ = ‖v‖)
    (hu_smul : ∀ (t : ℂ) (v : EuclideanSpace ℂ (Fin 3)), u (t • v) = σ t • u v)
    (huInv_smul : ∀ (t : ℂ) (v : EuclideanSpace ℂ (Fin 3)), uInv (t • v) = σ t • uInv v)
    (hu_mem : ∀ v, fermatForm a b c k v = 0 → fermatForm a b c k (u v) = 0)
    (huInv_mem : ∀ v, fermatForm a b c k v = 0 → fermatForm a b c k (uInv v) = 0)
    (hleft : ∀ v, uInv (u v) = v) (hright : ∀ v, u (uInv v) = v) :
    FermatCurve a b c k ≃ₜ FermatCurve a b c k where
  toFun := mkSemiUnitaryMap σ hσ_norm u hu_norm hu_smul hu_mem
  invFun := mkSemiUnitaryMap σ hσ_norm uInv huInv_norm huInv_smul huInv_mem
  left_inv p := by
    obtain ⟨z, hz, rfl⟩ := mk_surjective a b c k p
    apply Subtype.ext
    have h1 : mkSemiUnitaryMap σ hσ_norm u hu_norm hu_smul hu_mem (mk a b c k z hz) =
        mk a b c k ⟨u z.1, by
          rw [mem_sphere_zero_iff_norm, hu_norm, mem_sphere_zero_iff_norm.1 z.2]⟩
          (hu_mem z.1 hz) := Subtype.ext (val_mkSemiUnitaryMap_mk ..)
    rw [h1, val_mkSemiUnitaryMap_mk, val_mk]
    congr 1
    exact Subtype.ext (hleft z.1)
  right_inv p := by
    obtain ⟨z, hz, rfl⟩ := mk_surjective a b c k p
    apply Subtype.ext
    have h1 : mkSemiUnitaryMap σ hσ_norm uInv huInv_norm huInv_smul huInv_mem (mk a b c k z hz) =
        mk a b c k ⟨uInv z.1, by
          rw [mem_sphere_zero_iff_norm, huInv_norm, mem_sphere_zero_iff_norm.1 z.2]⟩
          (huInv_mem z.1 hz) := Subtype.ext (val_mkSemiUnitaryMap_mk ..)
    rw [h1, val_mkSemiUnitaryMap_mk, val_mk]
    congr 1
    exact Subtype.ext (hright z.1)
  continuous_toFun := continuous_mkSemiUnitaryMap σ hσ_norm u hu_cont hu_norm hu_smul hu_mem
  continuous_invFun :=
    continuous_mkSemiUnitaryMap σ hσ_norm uInv huInv_cont huInv_norm huInv_smul huInv_mem

private lemma exp_two_pi_I_div_pow (k : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))) ^ k = 1 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [← Complex.exp_nat_mul]
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
    have h : (k : ℂ) * (2 * Real.pi * Complex.I / (k : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hkC]
    rw [h]
    exact Complex.exp_two_pi_mul_I

private lemma exp_neg_two_pi_I_div_pow (k : ℕ) :
    (Complex.exp (-(2 * Real.pi * Complex.I / (k : ℂ)))) ^ k = 1 := by
  rw [Complex.exp_neg, inv_pow, exp_two_pi_I_div_pow, inv_one]

private lemma norm_exp_two_pi_I_div (k : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I / (k : ℂ) =
      ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_exp_neg_two_pi_I_div (k : ℕ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I / (k : ℂ)))‖ = 1 := by
  rw [Complex.exp_neg, norm_inv, norm_exp_two_pi_I_div, inv_one]

private lemma exp_two_pi_I_div_three_k_pow {k : ℕ} (hk : 1 ≤ k) :
    (Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ)))) ^ k = cubeRootUnity := by
  rw [← Complex.exp_nat_mul, cubeRootUnity_def]
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  congr 1
  field_simp [hkC]

private lemma exp_neg_two_pi_I_div_three_k_pow {k : ℕ} (hk : 1 ≤ k) :
    (Complex.exp (-(2 * Real.pi * Complex.I / (3 * (k : ℂ))))) ^ k = cubeRootUnity ^ 2 := by
  rw [Complex.exp_neg, inv_pow, exp_two_pi_I_div_three_k_pow hk]
  apply inv_eq_of_mul_eq_one_right
  calc cubeRootUnity * cubeRootUnity ^ 2 = cubeRootUnity ^ 3 := by ring
    _ = 1 := cubeRootUnity_pow_three

private lemma exp_four_pi_I_div_three_k_pow {k : ℕ} (hk : 1 ≤ k) :
    (Complex.exp (4 * Real.pi * Complex.I / (3 * (k : ℂ)))) ^ k = cubeRootUnity ^ 2 := by
  have h : 4 * (Real.pi : ℂ) * Complex.I / (3 * (k : ℂ)) =
      ((2 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (3 * (k : ℂ))) := by
    push_cast
    ring
  rw [h, Complex.exp_nat_mul, pow_right_comm, exp_two_pi_I_div_three_k_pow hk]

private lemma norm_exp_two_pi_I_div_three_k (k : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ)))‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I / (3 * (k : ℂ)) =
      ((2 * Real.pi / (3 * (k : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_exp_neg_two_pi_I_div_three_k (k : ℕ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I / (3 * (k : ℂ))))‖ = 1 := by
  rw [Complex.exp_neg, norm_inv, norm_exp_two_pi_I_div_three_k, inv_one]

private lemma norm_exp_four_pi_I_div_three_k (k : ℕ) :
    ‖Complex.exp (4 * Real.pi * Complex.I / (3 * (k : ℂ)))‖ = 1 := by
  have h : 4 * (Real.pi : ℂ) * Complex.I / (3 * (k : ℂ)) =
      ((4 * Real.pi / (3 * (k : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

private def phi1Vec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  vec3 (Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) * v 0) (v 1) (v 2)

private def phi1InvVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  vec3 (Complex.exp (-(2 * Real.pi * Complex.I / (k : ℂ))) * v 0) (v 1) (v 2)

private lemma continuous_phi1Vec (k : ℕ) : Continuous (phi1Vec k) :=
  continuous_vec3 (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℂ) 0).continuous)
    (EuclideanSpace.proj (𝕜 := ℂ) 1).continuous (EuclideanSpace.proj (𝕜 := ℂ) 2).continuous

private lemma continuous_phi1InvVec (k : ℕ) : Continuous (phi1InvVec k) :=
  continuous_vec3 (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℂ) 0).continuous)
    (EuclideanSpace.proj (𝕜 := ℂ) 1).continuous (EuclideanSpace.proj (𝕜 := ℂ) 2).continuous

private lemma norm_phi1Vec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) : ‖phi1Vec k v‖ = ‖v‖ :=
  norm_eq_of_norm_sq_eq <| by
    rw [phi1Vec, norm_vec3_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [norm_exp_two_pi_I_div, add_assoc]

private lemma norm_phi1InvVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) : ‖phi1InvVec k v‖ = ‖v‖ :=
  norm_eq_of_norm_sq_eq <| by
    rw [phi1InvVec, norm_vec3_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [norm_exp_neg_two_pi_I_div, add_assoc]

private lemma phi1Vec_smul (k : ℕ) (t : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    phi1Vec k (t • v) = (RingHom.id ℂ) t • phi1Vec k v :=
  vec3_ext (by simp [phi1Vec, vec3_apply_zero]; ring)
    (by simp [phi1Vec, vec3_apply_one]) (by simp [phi1Vec, vec3_apply_two])

private lemma phi1InvVec_smul (k : ℕ) (t : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    phi1InvVec k (t • v) = (RingHom.id ℂ) t • phi1InvVec k v :=
  vec3_ext (by simp [phi1InvVec, vec3_apply_zero]; ring)
    (by simp [phi1InvVec, vec3_apply_one]) (by simp [phi1InvVec, vec3_apply_two])

private lemma fermatForm_phi1Vec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3))
    (hv : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0) :
    fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (phi1Vec k v) = 0 := by
  simp only [fermatForm_apply, phi1Vec, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
    mul_pow, exp_two_pi_I_div_pow, one_mul] at hv ⊢
  exact hv

private lemma fermatForm_phi1InvVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3))
    (hv : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0) :
    fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (phi1InvVec k v) = 0 := by
  simp only [fermatForm_apply, phi1InvVec, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
    mul_pow, exp_neg_two_pi_I_div_pow, one_mul] at hv ⊢
  exact hv

/-- The holomorphic diagonal automorphism `φ₁ : [x : y : z] ↦ [exp(2πi/k) x : y : z]` of
`twistedFermatCurve k`. -/
def phi1 (k : ℕ) : twistedFermatCurve k ≃ₜ twistedFermatCurve k :=
  mkSemiUnitaryHomeomorph (RingHom.id ℂ) (fun _ ↦ rfl) (phi1Vec k) (phi1InvVec k)
    (continuous_phi1Vec k) (continuous_phi1InvVec k)
    (norm_phi1Vec k) (norm_phi1InvVec k)
    (phi1Vec_smul k) (phi1InvVec_smul k)
    (fermatForm_phi1Vec k) (fermatForm_phi1InvVec k)
    (fun v ↦ vec3_ext
      (by simp [phi1InvVec, phi1Vec, vec3_apply_zero, ← mul_assoc, ← Complex.exp_add])
      (by simp [phi1InvVec, phi1Vec, vec3_apply_one])
      (by simp [phi1InvVec, phi1Vec, vec3_apply_two]))
    (fun v ↦ vec3_ext
      (by simp [phi1InvVec, phi1Vec, vec3_apply_zero, ← mul_assoc, ← Complex.exp_add])
      (by simp [phi1InvVec, phi1Vec, vec3_apply_one])
      (by simp [phi1InvVec, phi1Vec, vec3_apply_two]))

/-- Action of `phi1 k` on homogeneous coordinates `[x : y : z]`. -/
theorem phi1_apply_mkVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) (hv : v ≠ 0)
    (hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0)
    (hv' : WithLp.toLp 2 ![Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) * v 0, v 1, v 2] ≠ 0)
    (hf' : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k
      (WithLp.toLp 2 ![Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) * v 0, v 1, v 2]) = 0) :
    phi1 k (mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k v hv hf) =
      mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k
        (WithLp.toLp 2 ![Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) * v 0, v 1, v 2])
        hv' hf' :=
  mkSemiUnitaryMap_mkVec (RingHom.id ℂ) (fun _ ↦ rfl) (fun _ ↦ rfl) (phi1Vec k)
    (norm_phi1Vec k) (phi1Vec_smul k) (fermatForm_phi1Vec k) v hv hf hv'

/-- Action of `(phi1 k).symm` on homogeneous coordinates `[x : y : z]`. -/
theorem phi1_symm_apply_mkVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) (hv : v ≠ 0)
    (hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0)
    (hv' : WithLp.toLp 2
      ![Complex.exp (-(2 * Real.pi * Complex.I / (k : ℂ))) * v 0, v 1, v 2] ≠ 0)
    (hf' : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (WithLp.toLp 2
      ![Complex.exp (-(2 * Real.pi * Complex.I / (k : ℂ))) * v 0, v 1, v 2]) = 0) :
    (phi1 k).symm (mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k v hv hf) =
      mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k
        (WithLp.toLp 2 ![Complex.exp (-(2 * Real.pi * Complex.I / (k : ℂ))) * v 0, v 1, v 2])
        hv' hf' :=
  mkSemiUnitaryMap_mkVec (RingHom.id ℂ) (fun _ ↦ rfl) (fun _ ↦ rfl) (phi1InvVec k)
    (norm_phi1InvVec k) (phi1InvVec_smul k) (fermatForm_phi1InvVec k) v hv hf hv'

private def phi2Vec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  vec3 (v 0) (Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) * v 1) (v 2)

private def phi2InvVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  vec3 (v 0) (Complex.exp (-(2 * Real.pi * Complex.I / (k : ℂ))) * v 1) (v 2)

private lemma continuous_phi2Vec (k : ℕ) : Continuous (phi2Vec k) :=
  continuous_vec3 (EuclideanSpace.proj (𝕜 := ℂ) 0).continuous
    (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℂ) 1).continuous)
    (EuclideanSpace.proj (𝕜 := ℂ) 2).continuous

private lemma continuous_phi2InvVec (k : ℕ) : Continuous (phi2InvVec k) :=
  continuous_vec3 (EuclideanSpace.proj (𝕜 := ℂ) 0).continuous
    (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℂ) 1).continuous)
    (EuclideanSpace.proj (𝕜 := ℂ) 2).continuous

private lemma norm_phi2Vec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) : ‖phi2Vec k v‖ = ‖v‖ :=
  norm_eq_of_norm_sq_eq <| by
    rw [phi2Vec, norm_vec3_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [norm_exp_two_pi_I_div, add_assoc]

private lemma norm_phi2InvVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) : ‖phi2InvVec k v‖ = ‖v‖ :=
  norm_eq_of_norm_sq_eq <| by
    rw [phi2InvVec, norm_vec3_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [norm_exp_neg_two_pi_I_div, add_assoc]

private lemma phi2Vec_smul (k : ℕ) (t : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    phi2Vec k (t • v) = (RingHom.id ℂ) t • phi2Vec k v :=
  vec3_ext (by simp [phi2Vec, vec3_apply_zero])
    (by simp [phi2Vec, vec3_apply_one]; ring) (by simp [phi2Vec, vec3_apply_two])

private lemma phi2InvVec_smul (k : ℕ) (t : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    phi2InvVec k (t • v) = (RingHom.id ℂ) t • phi2InvVec k v :=
  vec3_ext (by simp [phi2InvVec, vec3_apply_zero])
    (by simp [phi2InvVec, vec3_apply_one]; ring) (by simp [phi2InvVec, vec3_apply_two])

private lemma fermatForm_phi2Vec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3))
    (hv : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0) :
    fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (phi2Vec k v) = 0 := by
  simp only [fermatForm_apply, phi2Vec, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
    mul_pow, exp_two_pi_I_div_pow, one_mul] at hv ⊢
  exact hv

private lemma fermatForm_phi2InvVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3))
    (hv : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0) :
    fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (phi2InvVec k v) = 0 := by
  simp only [fermatForm_apply, phi2InvVec, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
    mul_pow, exp_neg_two_pi_I_div_pow, one_mul] at hv ⊢
  exact hv

/-- The holomorphic diagonal automorphism `φ₂ : [x : y : z] ↦ [x : exp(2πi/k) y : z]` of
`twistedFermatCurve k`. -/
def phi2 (k : ℕ) : twistedFermatCurve k ≃ₜ twistedFermatCurve k :=
  mkSemiUnitaryHomeomorph (RingHom.id ℂ) (fun _ ↦ rfl) (phi2Vec k) (phi2InvVec k)
    (continuous_phi2Vec k) (continuous_phi2InvVec k)
    (norm_phi2Vec k) (norm_phi2InvVec k)
    (phi2Vec_smul k) (phi2InvVec_smul k)
    (fermatForm_phi2Vec k) (fermatForm_phi2InvVec k)
    (fun v ↦ vec3_ext (by simp [phi2InvVec, phi2Vec, vec3_apply_zero])
      (by simp [phi2InvVec, phi2Vec, vec3_apply_one, ← mul_assoc, ← Complex.exp_add])
      (by simp [phi2InvVec, phi2Vec, vec3_apply_two]))
    (fun v ↦ vec3_ext (by simp [phi2InvVec, phi2Vec, vec3_apply_zero])
      (by simp [phi2InvVec, phi2Vec, vec3_apply_one, ← mul_assoc, ← Complex.exp_add])
      (by simp [phi2InvVec, phi2Vec, vec3_apply_two]))

/-- Action of `phi2 k` on homogeneous coordinates `[x : y : z]`. -/
theorem phi2_apply_mkVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) (hv : v ≠ 0)
    (hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0)
    (hv' : WithLp.toLp 2 ![v 0, Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) * v 1, v 2] ≠ 0)
    (hf' : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k
      (WithLp.toLp 2 ![v 0, Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) * v 1, v 2]) = 0) :
    phi2 k (mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k v hv hf) =
      mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k
        (WithLp.toLp 2 ![v 0, Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) * v 1, v 2])
        hv' hf' :=
  mkSemiUnitaryMap_mkVec (RingHom.id ℂ) (fun _ ↦ rfl) (fun _ ↦ rfl) (phi2Vec k)
    (norm_phi2Vec k) (phi2Vec_smul k) (fermatForm_phi2Vec k) v hv hf hv'

/-- Action of `(phi2 k).symm` on homogeneous coordinates `[x : y : z]`. -/
theorem phi2_symm_apply_mkVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) (hv : v ≠ 0)
    (hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0)
    (hv' : WithLp.toLp 2
      ![v 0, Complex.exp (-(2 * Real.pi * Complex.I / (k : ℂ))) * v 1, v 2] ≠ 0)
    (hf' : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (WithLp.toLp 2
      ![v 0, Complex.exp (-(2 * Real.pi * Complex.I / (k : ℂ))) * v 1, v 2]) = 0) :
    (phi2 k).symm (mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k v hv hf) =
      mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k
        (WithLp.toLp 2 ![v 0, Complex.exp (-(2 * Real.pi * Complex.I / (k : ℂ))) * v 1, v 2])
        hv' hf' :=
  mkSemiUnitaryMap_mkVec (RingHom.id ℂ) (fun _ ↦ rfl) (fun _ ↦ rfl) (phi2InvVec k)
    (norm_phi2InvVec k) (phi2InvVec_smul k) (fermatForm_phi2InvVec k) v hv hf hv'

private def sigmaVec (v : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  vec3 (v 1) (v 2) (v 0)

private def sigmaInvVec (v : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  vec3 (v 2) (v 0) (v 1)

private lemma continuous_sigmaVec : Continuous sigmaVec :=
  continuous_vec3 (EuclideanSpace.proj (𝕜 := ℂ) 1).continuous
    (EuclideanSpace.proj (𝕜 := ℂ) 2).continuous (EuclideanSpace.proj (𝕜 := ℂ) 0).continuous

private lemma continuous_sigmaInvVec : Continuous sigmaInvVec :=
  continuous_vec3 (EuclideanSpace.proj (𝕜 := ℂ) 2).continuous
    (EuclideanSpace.proj (𝕜 := ℂ) 0).continuous (EuclideanSpace.proj (𝕜 := ℂ) 1).continuous

private lemma norm_sigmaVec (v : EuclideanSpace ℂ (Fin 3)) : ‖sigmaVec v‖ = ‖v‖ :=
  norm_eq_of_norm_sq_eq <| by
    rw [sigmaVec, norm_vec3_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    ring

private lemma norm_sigmaInvVec (v : EuclideanSpace ℂ (Fin 3)) : ‖sigmaInvVec v‖ = ‖v‖ :=
  norm_eq_of_norm_sq_eq <| by
    rw [sigmaInvVec, norm_vec3_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    ring

private lemma sigmaVec_smul (t : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    sigmaVec (t • v) = (RingHom.id ℂ) t • sigmaVec v :=
  vec3_ext (by simp [sigmaVec, vec3_apply_zero])
    (by simp [sigmaVec, vec3_apply_one]) (by simp [sigmaVec, vec3_apply_two])

private lemma sigmaInvVec_smul (t : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    sigmaInvVec (t • v) = (RingHom.id ℂ) t • sigmaInvVec v :=
  vec3_ext (by simp [sigmaInvVec, vec3_apply_zero])
    (by simp [sigmaInvVec, vec3_apply_one]) (by simp [sigmaInvVec, vec3_apply_two])

private lemma fermatForm_sigmaVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3))
    (hv : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0) :
    fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (sigmaVec v) = 0 := by
  simp only [fermatForm_apply, sigmaVec, vec3_apply_zero, vec3_apply_one,
    vec3_apply_two] at hv ⊢
  have h3 := cubeRootUnity_pow_three
  calc 1 * v 1 ^ k + cubeRootUnity * v 2 ^ k + cubeRootUnity ^ 2 * v 0 ^ k
      = cubeRootUnity ^ 2 * (1 * v 0 ^ k + cubeRootUnity * v 1 ^ k +
          cubeRootUnity ^ 2 * v 2 ^ k) := by
        linear_combination -v 1 ^ k * h3 - cubeRootUnity * v 2 ^ k * h3
    _ = 0 := by rw [hv, mul_zero]

private lemma fermatForm_sigmaInvVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3))
    (hv : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0) :
    fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (sigmaInvVec v) = 0 := by
  simp only [fermatForm_apply, sigmaInvVec, vec3_apply_zero, vec3_apply_one,
    vec3_apply_two] at hv ⊢
  have h3 := cubeRootUnity_pow_three
  calc 1 * v 2 ^ k + cubeRootUnity * v 0 ^ k + cubeRootUnity ^ 2 * v 1 ^ k
      = cubeRootUnity * (1 * v 0 ^ k + cubeRootUnity * v 1 ^ k +
          cubeRootUnity ^ 2 * v 2 ^ k) := by
        linear_combination -v 2 ^ k * h3
    _ = 0 := by rw [hv, mul_zero]

/-- The cyclic coordinate-shift automorphism `σ : [x : y : z] ↦ [y : z : x]` of
`twistedFermatCurve k`. -/
def sigma (k : ℕ) : twistedFermatCurve k ≃ₜ twistedFermatCurve k :=
  mkSemiUnitaryHomeomorph (RingHom.id ℂ) (fun _ ↦ rfl) sigmaVec sigmaInvVec
    continuous_sigmaVec continuous_sigmaInvVec norm_sigmaVec norm_sigmaInvVec
    sigmaVec_smul sigmaInvVec_smul (fermatForm_sigmaVec k) (fermatForm_sigmaInvVec k)
    (fun _ ↦ vec3_ext rfl rfl rfl) (fun _ ↦ vec3_ext rfl rfl rfl)

/-- Action of `sigma k` on homogeneous coordinates `[x : y : z]`. -/
theorem sigma_apply_mkVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) (hv : v ≠ 0)
    (hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0)
    (hv' : WithLp.toLp 2 ![v 1, v 2, v 0] ≠ 0)
    (hf' : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (WithLp.toLp 2 ![v 1, v 2, v 0]) = 0) :
    sigma k (mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k v hv hf) =
      mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k (WithLp.toLp 2 ![v 1, v 2, v 0]) hv' hf' :=
  mkSemiUnitaryMap_mkVec (RingHom.id ℂ) (fun _ ↦ rfl) (fun _ ↦ rfl) sigmaVec
    norm_sigmaVec sigmaVec_smul (fermatForm_sigmaVec k) v hv hf hv'

/-- Action of `(sigma k).symm` on homogeneous coordinates `[x : y : z]`. -/
theorem sigma_symm_apply_mkVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) (hv : v ≠ 0)
    (hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0)
    (hv' : WithLp.toLp 2 ![v 2, v 0, v 1] ≠ 0)
    (hf' : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (WithLp.toLp 2 ![v 2, v 0, v 1]) = 0) :
    (sigma k).symm (mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k v hv hf) =
      mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k (WithLp.toLp 2 ![v 2, v 0, v 1]) hv' hf' :=
  mkSemiUnitaryMap_mkVec (RingHom.id ℂ) (fun _ ↦ rfl) (fun _ ↦ rfl) sigmaInvVec
    norm_sigmaInvVec sigmaInvVec_smul (fermatForm_sigmaInvVec k) v hv hf hv'

private def deltaVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  vec3 (Complex.exp (-(2 * Real.pi * Complex.I / (3 * (k : ℂ)))) * v 2)
    (v 1) (Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) * v 0)

private lemma continuous_deltaVec (k : ℕ) : Continuous (deltaVec k) :=
  continuous_vec3 (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℂ) 2).continuous)
    (EuclideanSpace.proj (𝕜 := ℂ) 1).continuous
    (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℂ) 0).continuous)

private lemma norm_deltaVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) : ‖deltaVec k v‖ = ‖v‖ :=
  norm_eq_of_norm_sq_eq <| by
    rw [deltaVec, norm_vec3_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [norm_exp_two_pi_I_div_three_k, norm_exp_neg_two_pi_I_div_three_k]
    ring

private lemma deltaVec_smul (k : ℕ) (t : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    deltaVec k (t • v) = (RingHom.id ℂ) t • deltaVec k v :=
  vec3_ext (by simp [deltaVec, vec3_apply_zero]; ring)
    (by simp [deltaVec, vec3_apply_one]) (by simp [deltaVec, vec3_apply_two]; ring)

private lemma fermatForm_deltaVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3))
    (hv : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0) :
    fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (deltaVec k v) = 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [fermatForm_apply, one_add_cubeRootUnity_add_sq]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
    simp only [fermatForm_apply, deltaVec, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      mul_pow, exp_neg_two_pi_I_div_three_k_pow hk1,
      exp_two_pi_I_div_three_k_pow hk1] at hv ⊢
    have h3 := cubeRootUnity_pow_three
    linear_combination hv + v 0 ^ k * h3

/-- The holomorphic involution `δ : [x : y : z] ↦ [exp(-2πi/(3k)) z : y : exp(2πi/(3k)) x]` of
`twistedFermatCurve k`. -/
def delta (k : ℕ) : twistedFermatCurve k ≃ₜ twistedFermatCurve k :=
  mkSemiUnitaryHomeomorph (RingHom.id ℂ) (fun _ ↦ rfl) (deltaVec k) (deltaVec k)
    (continuous_deltaVec k) (continuous_deltaVec k)
    (norm_deltaVec k) (norm_deltaVec k)
    (deltaVec_smul k) (deltaVec_smul k)
    (fermatForm_deltaVec k) (fermatForm_deltaVec k)
    (fun v ↦ vec3_ext
      (by simp [deltaVec, vec3_apply_zero, vec3_apply_two, ← mul_assoc, ← Complex.exp_add])
      (by simp [deltaVec, vec3_apply_one])
      (by simp [deltaVec, vec3_apply_zero, vec3_apply_two, ← mul_assoc, ← Complex.exp_add]))
    (fun v ↦ vec3_ext
      (by simp [deltaVec, vec3_apply_zero, vec3_apply_two, ← mul_assoc, ← Complex.exp_add])
      (by simp [deltaVec, vec3_apply_one])
      (by simp [deltaVec, vec3_apply_zero, vec3_apply_two, ← mul_assoc, ← Complex.exp_add]))

/-- Action of `delta k` on homogeneous coordinates `[x : y : z]`. -/
theorem delta_apply_mkVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) (hv : v ≠ 0)
    (hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0)
    (hv' : WithLp.toLp 2
      ![Complex.exp (-(2 * Real.pi * Complex.I / (3 * (k : ℂ)))) * v 2, v 1,
        Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) * v 0] ≠ 0)
    (hf' : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (WithLp.toLp 2
      ![Complex.exp (-(2 * Real.pi * Complex.I / (3 * (k : ℂ)))) * v 2, v 1,
        Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) * v 0]) = 0) :
    delta k (mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k v hv hf) =
      mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k (WithLp.toLp 2
        ![Complex.exp (-(2 * Real.pi * Complex.I / (3 * (k : ℂ)))) * v 2, v 1,
          Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) * v 0]) hv' hf' :=
  mkSemiUnitaryMap_mkVec (RingHom.id ℂ) (fun _ ↦ rfl) (fun _ ↦ rfl) (deltaVec k)
    (norm_deltaVec k) (deltaVec_smul k) (fermatForm_deltaVec k) v hv hf hv'

private def muVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  vec3 (starRingEnd ℂ (v 0))
    (Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) * starRingEnd ℂ (v 1))
    (Complex.exp (4 * Real.pi * Complex.I / (3 * (k : ℂ))) * starRingEnd ℂ (v 2))

private lemma conj_exp_two_pi_I_div_three_k (k : ℕ) :
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ)))) =
      Complex.exp (-(2 * Real.pi * Complex.I / (3 * (k : ℂ)))) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_natCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma conj_exp_four_pi_I_div_three_k (k : ℕ) :
    starRingEnd ℂ (Complex.exp (4 * Real.pi * Complex.I / (3 * (k : ℂ)))) =
      Complex.exp (-(4 * Real.pi * Complex.I / (3 * (k : ℂ)))) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_natCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma continuous_muVec (k : ℕ) : Continuous (muVec k) :=
  continuous_vec3 (Complex.continuous_conj.comp (EuclideanSpace.proj (𝕜 := ℂ) 0).continuous)
    (continuous_const.mul
      (Complex.continuous_conj.comp (EuclideanSpace.proj (𝕜 := ℂ) 1).continuous))
    (continuous_const.mul
      (Complex.continuous_conj.comp (EuclideanSpace.proj (𝕜 := ℂ) 2).continuous))

private lemma norm_muVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) : ‖muVec k v‖ = ‖v‖ :=
  norm_eq_of_norm_sq_eq <| by
    rw [muVec, norm_vec3_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [norm_exp_two_pi_I_div_three_k, norm_exp_four_pi_I_div_three_k, add_assoc]

private lemma muVec_smul (k : ℕ) (t : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    muVec k (t • v) = (starRingEnd ℂ) t • muVec k v :=
  vec3_ext (by simp [muVec, vec3_apply_zero])
    (by simp [muVec, vec3_apply_one]; ring) (by simp [muVec, vec3_apply_two]; ring)

private lemma fermatForm_muVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3))
    (hv : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0) :
    fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (muVec k v) = 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [fermatForm_apply, one_add_cubeRootUnity_add_sq]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
    have hconj := congrArg (starRingEnd ℂ) hv
    simp only [fermatForm_apply, map_add, map_mul, map_one, map_pow, map_zero,
      starRingEnd_cubeRootUnity] at hconj
    simp only [fermatForm_apply, muVec, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      mul_pow, exp_two_pi_I_div_three_k_pow hk1, exp_four_pi_I_div_three_k_pow hk1]
    linear_combination hconj

/-- The anti-holomorphic involution
`μ : [x : y : z] ↦ [x̄ : exp(2πi/(3k)) ȳ : exp(4πi/(3k)) z̄]` of `twistedFermatCurve k`. -/
def mu (k : ℕ) : twistedFermatCurve k ≃ₜ twistedFermatCurve k :=
  mkSemiUnitaryHomeomorph (starRingEnd ℂ) (fun t ↦ Complex.norm_conj t) (muVec k) (muVec k)
    (continuous_muVec k) (continuous_muVec k)
    (norm_muVec k) (norm_muVec k)
    (muVec_smul k) (muVec_smul k)
    (fermatForm_muVec k) (fermatForm_muVec k)
    (fun v ↦ vec3_ext (by simp [muVec, vec3_apply_zero])
      (by simp [muVec, vec3_apply_one, conj_exp_two_pi_I_div_three_k, ← mul_assoc,
        ← Complex.exp_add])
      (by simp [muVec, vec3_apply_two, conj_exp_four_pi_I_div_three_k, ← mul_assoc,
        ← Complex.exp_add]))
    (fun v ↦ vec3_ext (by simp [muVec, vec3_apply_zero])
      (by simp [muVec, vec3_apply_one, conj_exp_two_pi_I_div_three_k, ← mul_assoc,
        ← Complex.exp_add])
      (by simp [muVec, vec3_apply_two, conj_exp_four_pi_I_div_three_k, ← mul_assoc,
        ← Complex.exp_add]))

/-- Action of `mu k` on homogeneous coordinates `[x : y : z]`. -/
theorem mu_apply_mkVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) (hv : v ≠ 0)
    (hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0)
    (hv' : WithLp.toLp 2 ![starRingEnd ℂ (v 0),
      Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) * starRingEnd ℂ (v 1),
      Complex.exp (4 * Real.pi * Complex.I / (3 * (k : ℂ))) * starRingEnd ℂ (v 2)] ≠ 0)
    (hf' : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (WithLp.toLp 2 ![starRingEnd ℂ (v 0),
      Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) * starRingEnd ℂ (v 1),
      Complex.exp (4 * Real.pi * Complex.I / (3 * (k : ℂ))) * starRingEnd ℂ (v 2)]) = 0) :
    mu k (mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k v hv hf) =
      mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k (WithLp.toLp 2 ![starRingEnd ℂ (v 0),
        Complex.exp (2 * Real.pi * Complex.I / (3 * (k : ℂ))) * starRingEnd ℂ (v 1),
        Complex.exp (4 * Real.pi * Complex.I / (3 * (k : ℂ))) * starRingEnd ℂ (v 2)]) hv' hf' :=
  mkSemiUnitaryMap_mkVec (starRingEnd ℂ) (fun t ↦ Complex.norm_conj t)
    (fun r ↦ Complex.conj_ofReal r) (muVec k)
    (norm_muVec k) (muVec_smul k) (fermatForm_muVec k) v hv hf hv'

private def kappaVec (v : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  vec3 (starRingEnd ℂ (v 0)) (starRingEnd ℂ (v 2)) (starRingEnd ℂ (v 1))

private lemma continuous_kappaVec : Continuous kappaVec :=
  continuous_vec3 (Complex.continuous_conj.comp (EuclideanSpace.proj (𝕜 := ℂ) 0).continuous)
    (Complex.continuous_conj.comp (EuclideanSpace.proj (𝕜 := ℂ) 2).continuous)
    (Complex.continuous_conj.comp (EuclideanSpace.proj (𝕜 := ℂ) 1).continuous)

private lemma norm_kappaVec (v : EuclideanSpace ℂ (Fin 3)) : ‖kappaVec v‖ = ‖v‖ :=
  norm_eq_of_norm_sq_eq <| by
    rw [kappaVec, norm_vec3_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
    ring

private lemma kappaVec_smul (t : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    kappaVec (t • v) = (starRingEnd ℂ) t • kappaVec v :=
  vec3_ext (by simp [kappaVec, vec3_apply_zero])
    (by simp [kappaVec, vec3_apply_one]) (by simp [kappaVec, vec3_apply_two])

private lemma fermatForm_kappaVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3))
    (hv : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0) :
    fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k (kappaVec v) = 0 := by
  have hconj := congrArg (starRingEnd ℂ) hv
  simp only [fermatForm_apply, map_add, map_mul, map_one, map_pow, map_zero,
    starRingEnd_cubeRootUnity] at hconj
  simp only [fermatForm_apply, kappaVec, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  linear_combination hconj - cubeRootUnity * (starRingEnd ℂ (v 2)) ^ k * cubeRootUnity_pow_three

/-- The anti-holomorphic involution `κ : [x : y : z] ↦ [x̄ : z̄ : ȳ]` of
`twistedFermatCurve k`. -/
def kappa (k : ℕ) : twistedFermatCurve k ≃ₜ twistedFermatCurve k :=
  mkSemiUnitaryHomeomorph (starRingEnd ℂ) (fun t ↦ Complex.norm_conj t) kappaVec kappaVec
    continuous_kappaVec continuous_kappaVec norm_kappaVec norm_kappaVec
    kappaVec_smul kappaVec_smul (fermatForm_kappaVec k) (fermatForm_kappaVec k)
    (fun v ↦ vec3_ext (by simp [kappaVec, vec3_apply_zero])
      (by simp [kappaVec, vec3_apply_one, vec3_apply_two])
      (by simp [kappaVec, vec3_apply_one, vec3_apply_two]))
    (fun v ↦ vec3_ext (by simp [kappaVec, vec3_apply_zero])
      (by simp [kappaVec, vec3_apply_one, vec3_apply_two])
      (by simp [kappaVec, vec3_apply_one, vec3_apply_two]))

/-- Action of `kappa k` on homogeneous coordinates `[x : y : z]`. -/
theorem kappa_apply_mkVec (k : ℕ) (v : EuclideanSpace ℂ (Fin 3)) (hv : v ≠ 0)
    (hf : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k v = 0)
    (hv' : WithLp.toLp 2 ![starRingEnd ℂ (v 0), starRingEnd ℂ (v 2), starRingEnd ℂ (v 1)] ≠ 0)
    (hf' : fermatForm 1 cubeRootUnity (cubeRootUnity ^ 2) k
      (WithLp.toLp 2 ![starRingEnd ℂ (v 0), starRingEnd ℂ (v 2), starRingEnd ℂ (v 1)]) = 0) :
    kappa k (mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k v hv hf) =
      mkVec 1 cubeRootUnity (cubeRootUnity ^ 2) k
        (WithLp.toLp 2 ![starRingEnd ℂ (v 0), starRingEnd ℂ (v 2), starRingEnd ℂ (v 1)])
        hv' hf' :=
  mkSemiUnitaryMap_mkVec (starRingEnd ℂ) (fun t ↦ Complex.norm_conj t)
    (fun r ↦ Complex.conj_ofReal r) kappaVec
    norm_kappaVec kappaVec_smul (fermatForm_kappaVec k) v hv hf hv'

end ComplexFermatCurve
