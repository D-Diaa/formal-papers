module

public import PaperLib.Topology.BorsukUlam.AntipodalSphere
public import PaperLib.Topology.BorsukUlam.QuaternionicProjective

/-!
# Equivariant Projective Projections and Quaternionic Hopf Fibrations

This module constructs three fundamental $\mathbb{Z}/2\mathbb{Z}$-equivariant maps connecting odd
real projective spaces, quaternionic-involutive complex projective spaces, and antipodal Euclidean
spheres:
- The canonical $\mathbb{Z}/2\mathbb{Z}$-equivariant quotient projection
  $\mathbb{RP}^{4k-1} \to \mathbb{CP}^{2k-1}$ (`realToComplexProjectiveQuat`,
  `realToComplexProjectiveQuatMap`);
- The coordinatewise normalized quaternionic Hopf map
  $\mathbb{CP}^{2k-1} \to S^{3k-1}$ (`complexProjectiveQuatToSphere`) and its $k = 1$
  specialization $\mathbb{CP}^1 \to S^2$ (`hopfEquivariantMap`);
- The explicit hemisphere-gluing $\mathbb{Z}/2\mathbb{Z}$-equivariant map
  $S^2 \to \mathbb{CP}^1$ (`hopfInverseEquivariantMap`) in the opposite direction at $k = 1$.

## Main declarations

- `complexToQuatSphere`, `realToComplexProjectiveQuat`, `realToComplexProjectiveQuatMap`:
  the $\mathbb{Z}/2\mathbb{Z}$-equivariant quotient projection
  $\mathbb{RP}^{4k-1} \to \mathbb{CP}^{2k-1}$.
- `quatImComponent`, `rawHopfVec`, `normalizedHopfToVec`, `complexProjectiveQuatToVec`,
  `complexProjectiveQuatSpherePt`, `complexProjectiveQuatToSphere`, `hopfEquivariantMap`:
  the coordinatewise quaternionic Hopf map $\mathbb{CP}^{2k-1} \to S^{3k-1}$ and its
  specialization $\mathbb{CP}^1 \to S^2$.
- `hopfNorthQuat`, `hopfNorthSphere`, `hopfInverseToComplexProjectiveQuat`,
  `hopfInverseEquivariantMap`: the explicit hemisphere-gluing $\mathbb{Z}/2\mathbb{Z}$-equivariant
  map $S^2 \to \mathbb{CP}^1$.
-/

@[expose] public section

section RealToComplexProjectiveQuat

open scoped Quaternion

/-- Pairing $(0, r)$ and $(1, r)$ along `finProdFinEquiv` preserves total sums over
$\{0, \dots, 2k - 1\}$. -/
theorem sum_pair_finProdFinEquiv {k : ℕ} (f : Fin (2 * k) → ℝ) :
    ∑ r : Fin k, (f (finProdFinEquiv (0, r)) + f (finProdFinEquiv (1, r))) =
      ∑ j : Fin (2 * k), f j := by
  have h1 : ∀ r : Fin k,
      f (finProdFinEquiv (0, r)) + f (finProdFinEquiv (1, r)) =
        ∑ b : Fin 2, f (finProdFinEquiv (b, r)) :=
    fun r ↦ (Fin.sum_univ_two fun b ↦ f (finProdFinEquiv (b, r))).symm
  simp_rw [h1]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type' (fun b r ↦ f (finProdFinEquiv (b, r)))]
  exact finProdFinEquiv.sum_comp f

/-- The map from `ComplexUnitSphere` to `QuatUnitSphere` identifying $S(\mathbb{C}^{2k})$ with
$S(\mathbb{H}^k)$ coordinatewise via `complexPairToQuat`. -/
def complexToQuatSphere (k : ℕ) (z : ComplexUnitSphere (2 * k)) : QuatUnitSphere k :=
  ⟨fun r ↦ complexPairToQuat (z.1 (finProdFinEquiv (0, r))) (z.1 (finProdFinEquiv (1, r))), by
    simp only [normSq_complexPairToQuat]
    rw [sum_pair_finProdFinEquiv (fun j ↦ Complex.normSq (z.1 j)), z.sum_normSq]⟩

/-- Explicit underlying coordinate map of `complexToQuatSphere`. -/
theorem complexToQuatSphere_def (k : ℕ) (z : ComplexUnitSphere (2 * k)) :
    (complexToQuatSphere k z).1 =
      fun r ↦ complexPairToQuat (z.1 (finProdFinEquiv (0, r))) (z.1 (finProdFinEquiv (1, r))) :=
  rfl

/-- Evaluating `complexToQuatSphere` at coordinate $r$ pairs the $(0, r)$ and $(1, r)$ complex
coordinates via `complexPairToQuat`. -/
@[simp, grind =]
theorem complexToQuatSphere_apply (k : ℕ) (z : ComplexUnitSphere (2 * k)) (r : Fin k) :
    (complexToQuatSphere k z).1 r =
      complexPairToQuat (z.1 (finProdFinEquiv (0, r))) (z.1 (finProdFinEquiv (1, r))) := rfl

/-- The sphere identification `complexToQuatSphere` is continuous. -/
theorem continuous_complexToQuatSphere (k : ℕ) : Continuous (complexToQuatSphere k) := by
  refine Continuous.subtype_mk ?_ _
  rw [continuous_pi_iff]
  intro r
  exact continuous_complexPairToQuat
    (ComplexUnitSphere.continuous_apply (finProdFinEquiv (0, r)))
    (ComplexUnitSphere.continuous_apply (finProdFinEquiv (1, r)))

/-- `complexToQuatSphere` commutes with antipodal negation. -/
@[simp, grind =]
theorem complexToQuatSphere_neg (k : ℕ) (z : ComplexUnitSphere (2 * k)) :
    complexToQuatSphere k (-z) = -complexToQuatSphere k z := by
  apply QuatUnitSphere.ext
  intro r
  rw [complexToQuatSphere_apply, QuatUnitSphere.neg_apply, complexToQuatSphere_apply]
  simp

/-- `complexToQuatSphere` intertwines `ComplexUnitSphere.mulI` with `QuatUnitSphere.mulJ`. -/
@[simp, grind =]
theorem complexToQuatSphere_mulI (k : ℕ) (z : ComplexUnitSphere (2 * k)) :
    complexToQuatSphere k (ComplexUnitSphere.mulI z) =
      QuatUnitSphere.mulJ (complexToQuatSphere k z) := by
  apply QuatUnitSphere.ext
  intro r
  rw [complexToQuatSphere_apply, QuatUnitSphere.mulJ_apply, complexToQuatSphere_apply]
  simp

/-- The canonical $\mathbb{Z}/2\mathbb{Z}$-equivariant quotient projection
$\mathbb{RP}^{4k-1} \to \mathbb{CP}^{2k-1}$. -/
noncomputable def realToComplexProjectiveQuat (k : ℕ) :
    RealProjectiveOdd (2 * k) → ComplexProjectiveQuat k :=
  Quotient.lift (fun z ↦ ComplexProjectiveQuat.mk (complexToQuatSphere k z)) (by
    rintro z w (rfl | rfl) <;> simp)

/-- Explicit `Quotient.lift` formula for `realToComplexProjectiveQuat`. -/
theorem realToComplexProjectiveQuat_def (k : ℕ) :
    realToComplexProjectiveQuat k =
      Quotient.lift (fun z ↦ ComplexProjectiveQuat.mk (complexToQuatSphere k z)) (by
        rintro z w (rfl | rfl) <;> simp) := rfl

/-- Evaluating `realToComplexProjectiveQuat` on `RealProjectiveOdd.mk` yields
`ComplexProjectiveQuat.mk` applied to `complexToQuatSphere`. -/
@[simp, grind =]
theorem realToComplexProjectiveQuat_mk (k : ℕ) (z : ComplexUnitSphere (2 * k)) :
    realToComplexProjectiveQuat k (RealProjectiveOdd.mk z) =
      ComplexProjectiveQuat.mk (complexToQuatSphere k z) := rfl

/-- The projective quotient map `realToComplexProjectiveQuat` is continuous. -/
theorem continuous_realToComplexProjectiveQuat (k : ℕ) :
    Continuous (realToComplexProjectiveQuat k) :=
  RealProjectiveOdd.isQuotientMap_mk.continuous_iff.mpr
    (ComplexProjectiveQuat.continuous_mk.comp (continuous_complexToQuatSphere k))

/-- `realToComplexProjectiveQuat` intertwines `RealProjectiveOdd.involution` with
`ComplexProjectiveQuat.involution`. -/
@[simp, grind =]
theorem realToComplexProjectiveQuat_involution (k : ℕ) (x : RealProjectiveOdd (2 * k)) :
    realToComplexProjectiveQuat k (RealProjectiveOdd.involution x) =
      ComplexProjectiveQuat.involution (realToComplexProjectiveQuat k x) := by
  induction x using RealProjectiveOdd.ind with
  | _ z =>
    rw [RealProjectiveOdd.involution_mk, realToComplexProjectiveQuat_mk,
      realToComplexProjectiveQuat_mk, ComplexProjectiveQuat.involution_mk,
      complexToQuatSphere_mulI]

/-- `realToComplexProjectiveQuat` is $\mathbb{Z}/2\mathbb{Z}$-equivariant under the multiplicative
group action of `Multiplicative (ZMod 2)`. -/
theorem realToComplexProjectiveQuat_smul (k : ℕ) (g : Multiplicative (ZMod 2))
    (x : RealProjectiveOdd (2 * k)) :
    realToComplexProjectiveQuat k (g • x) = g • realToComplexProjectiveQuat k x := by
  by_cases hg : g = 1
  · subst hg; simp
  · rw [RealProjectiveOdd.smul_of_ne_one hg, ComplexProjectiveQuat.smul_of_ne_one hg]
    exact realToComplexProjectiveQuat_involution k x

end RealToComplexProjectiveQuat

section CoordinatewiseHopfMap

open scoped Quaternion

/-- The $b$-th imaginary component ($b \in \{0, 1, 2\}$) of a quaternion $a \in \mathbb{H}$. -/
def quatImComponent (a : ℍ) (b : Fin 3) : ℝ :=
  ![a.imI, a.imJ, a.imK] b

/-- Explicit definitional formula for `quatImComponent`. -/
theorem quatImComponent_def (a : ℍ) (b : Fin 3) :
    quatImComponent a b = ![a.imI, a.imJ, a.imK] b := rfl

/-- The $0$-th imaginary component of $a \in \mathbb{H}$ is `a.imI`. -/
@[simp, grind =]
theorem quatImComponent_zero (a : ℍ) : quatImComponent a 0 = a.imI := rfl

/-- The $1$-st imaginary component of $a \in \mathbb{H}$ is `a.imJ`. -/
@[simp, grind =]
theorem quatImComponent_one (a : ℍ) : quatImComponent a 1 = a.imJ := rfl

/-- The $2$-nd imaginary component of $a \in \mathbb{H}$ is `a.imK`. -/
@[simp, grind =]
theorem quatImComponent_two (a : ℍ) : quatImComponent a 2 = a.imK := rfl

/-- For each fixed index $b$, `quatImComponent` in its first argument is continuous on
$\mathbb{H}$. -/
theorem continuous_quatImComponent (b : Fin 3) : Continuous (fun a : ℍ ↦ quatImComponent a b) := by
  fin_cases b
  · exact Quaternion.continuous_imI
  · exact Quaternion.continuous_imJ
  · exact Quaternion.continuous_imK

/-- `quatImComponent` commutes with negation on $\mathbb{H}$. -/
@[simp, grind =]
theorem quatImComponent_neg (a : ℍ) (b : Fin 3) :
    quatImComponent (-a) b = -quatImComponent a b := by
  fin_cases b <;> rfl

/-- The squares of `quatImComponent` of `quatHopf` at $a$ over $b \in \{0, 1, 2\}$ sum to the
square of `Quaternion.normSq` at $a$. -/
theorem sum_sq_quatImComponent_quatHopf (a : ℍ) :
    ∑ b : Fin 3, (quatImComponent (quatHopf a) b) ^ 2 = (Quaternion.normSq a) ^ 2 := by
  rw [Fin.sum_univ_three]
  simpa [← add_assoc] using sum_sq_im_quatHopf a

/-- Unnormalized coordinatewise Hopf map from `QuatUnitSphere` into $3k$-dimensional
`EuclideanSpace`, sending $q$ to the $3k$ imaginary components in component-major order via
`finProdFinEquiv`, `quatHopf`, and `quatImComponent`. -/
noncomputable def rawHopfVec {k : ℕ} (q : QuatUnitSphere k) : EuclideanSpace ℝ (Fin (3 * k)) :=
  WithLp.toLp 2 fun j : Fin (3 * k) ↦
    quatImComponent (quatHopf (q.1 (finProdFinEquiv.symm j).2)) (finProdFinEquiv.symm j).1

/-- Explicit definitional formula for `rawHopfVec`. -/
theorem rawHopfVec_def {k : ℕ} (q : QuatUnitSphere k) :
    rawHopfVec q = WithLp.toLp 2 fun j : Fin (3 * k) ↦
      quatImComponent (quatHopf (q.1 (finProdFinEquiv.symm j).2)) (finProdFinEquiv.symm j).1 :=
  rfl

/-- Evaluating `rawHopfVec` at index $j$ extracts `quatImComponent` of `quatHopf` along the
inverse of `finProdFinEquiv`. -/
@[simp, grind =]
theorem rawHopfVec_apply {k : ℕ} (q : QuatUnitSphere k) (j : Fin (3 * k)) :
    rawHopfVec q j =
      quatImComponent (quatHopf (q.1 (finProdFinEquiv.symm j).2)) (finProdFinEquiv.symm j).1 :=
  rfl

/-- The unnormalized coordinatewise Hopf map `rawHopfVec` is continuous. -/
theorem continuous_rawHopfVec (k : ℕ) :
    Continuous (rawHopfVec : QuatUnitSphere k → EuclideanSpace ℝ (Fin (3 * k))) := by
  rw [← (EuclideanSpace.equiv (Fin (3 * k)) ℝ).comp_continuous_iff, continuous_pi_iff]
  intro j
  exact (continuous_quatImComponent (finProdFinEquiv.symm j).1).comp
    (continuous_quatHopf.comp (QuatUnitSphere.continuous_apply (finProdFinEquiv.symm j).2))

/-- The squared coordinates of `rawHopfVec` sum to the sum of squares of `Quaternion.normSq` across
all coordinates of $q$. -/
theorem sum_sq_rawHopfVec {k : ℕ} (q : QuatUnitSphere k) :
    ∑ j : Fin (3 * k), (rawHopfVec q j) ^ 2 =
      ∑ r : Fin k, (Quaternion.normSq (q.1 r)) ^ 2 := by
  rw [← finProdFinEquiv.sum_comp (fun j ↦ (rawHopfVec q j) ^ 2), Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 : (∑ x : Fin 3, (rawHopfVec q (finProdFinEquiv (x, r))) ^ 2) =
      ∑ x : Fin 3, (quatImComponent (quatHopf (q.1 r)) x) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [rawHopfVec_apply, finProdFinEquiv.symm_apply_apply]
  rw [h1, sum_sq_quatImComponent_quatHopf]

/-- For every $q$ in `QuatUnitSphere`, `rawHopfVec` at $q$ is nonzero. -/
theorem rawHopfVec_ne_zero {k : ℕ} (q : QuatUnitSphere k) : rawHopfVec q ≠ 0 := by
  intro h0
  obtain ⟨r₀, hr₀⟩ := QuatUnitSphere.exists_ne_zero q
  have hpos : 0 < (Quaternion.normSq (q.1 r₀)) ^ 2 :=
    sq_pos_of_ne_zero (Quaternion.normSq_ne_zero.mpr hr₀)
  have hsum_pos : 0 < ∑ r : Fin k, (Quaternion.normSq (q.1 r)) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨r₀, Finset.mem_univ r₀, hpos⟩
  have hsum_zero : ∑ j : Fin (3 * k), (rawHopfVec q j) ^ 2 = 0 := by simp [h0]
  rw [sum_sq_rawHopfVec] at hsum_zero
  linarith

/-- For every $q$ in `QuatUnitSphere`, the norm of `rawHopfVec` at $q$ is nonzero. -/
theorem norm_rawHopfVec_ne_zero {k : ℕ} (q : QuatUnitSphere k) : ‖rawHopfVec q‖ ≠ 0 :=
  norm_ne_zero_iff.mpr (rawHopfVec_ne_zero q)

/-- For every $q$ in `QuatUnitSphere`, the norm of `rawHopfVec` at $q$ is strictly positive. -/
theorem norm_rawHopfVec_pos {k : ℕ} (q : QuatUnitSphere k) : 0 < ‖rawHopfVec q‖ :=
  norm_pos_iff.mpr (rawHopfVec_ne_zero q)

/-- `rawHopfVec` is constant on right $U(1)$-orbits under `quatU1Setoid`. -/
theorem rawHopfVec_eq_of_rel {k : ℕ} {p q : QuatUnitSphere k} (h : (quatU1Setoid k).r p q) :
    rawHopfVec p = rawHopfVec q := by
  rw [quatU1Setoid_rel] at h
  rcases h with ⟨u, hu, hq⟩
  ext j
  simp only [rawHopfVec_apply, hq, quatHopf_mul_coeComplex _ hu]

/-- `rawHopfVec` intertwines `QuatUnitSphere.mulJ` with negation. -/
@[simp, grind =]
theorem rawHopfVec_mulJ {k : ℕ} (q : QuatUnitSphere k) :
    rawHopfVec (QuatUnitSphere.mulJ q) = -rawHopfVec q := by ext j; simp

/-- Radially normalized coordinatewise Hopf map from `QuatUnitSphere` into $\mathbb{R}^{3k}$. -/
noncomputable def normalizedHopfToVec {k : ℕ} (q : QuatUnitSphere k) : Fin (3 * k) → ℝ :=
  fun j ↦ ‖rawHopfVec q‖⁻¹ * rawHopfVec q j

/-- Explicit definitional formula for `normalizedHopfToVec`. -/
theorem normalizedHopfToVec_def {k : ℕ} (q : QuatUnitSphere k) :
    normalizedHopfToVec q = fun j ↦ ‖rawHopfVec q‖⁻¹ * rawHopfVec q j := rfl

/-- Evaluating `normalizedHopfToVec` at $j$ divides the $j$-th coordinate of `rawHopfVec` by
the Euclidean norm of `rawHopfVec`. -/
@[simp, grind =]
theorem normalizedHopfToVec_apply {k : ℕ} (q : QuatUnitSphere k) (j : Fin (3 * k)) :
    normalizedHopfToVec q j = ‖rawHopfVec q‖⁻¹ * rawHopfVec q j := rfl

/-- The normalized coordinatewise Hopf map `normalizedHopfToVec` is continuous. -/
theorem continuous_normalizedHopfToVec (k : ℕ) :
    Continuous (normalizedHopfToVec : QuatUnitSphere k → Fin (3 * k) → ℝ) := by
  rw [continuous_pi_iff]
  intro j
  exact ((continuous_norm.comp (continuous_rawHopfVec k)).inv₀ norm_rawHopfVec_ne_zero).mul
    ((EuclideanSpace.proj j).continuous.comp (continuous_rawHopfVec k))

/-- Viewing `normalizedHopfToVec` in `EuclideanSpace` agrees with inverse-norm scaling of
`rawHopfVec`. -/
theorem toLp_normalizedHopfToVec {k : ℕ} (q : QuatUnitSphere k) :
    WithLp.toLp 2 (normalizedHopfToVec q) = ‖rawHopfVec q‖⁻¹ • rawHopfVec q := by
  ext j; simp

/-- The Euclidean norm of `WithLp.toLp` of `normalizedHopfToVec` is $1$. -/
@[simp, grind =]
theorem norm_toLp_normalizedHopfToVec {k : ℕ} (q : QuatUnitSphere k) :
    ‖WithLp.toLp 2 (normalizedHopfToVec q)‖ = 1 := by
  rw [toLp_normalizedHopfToVec, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_rawHopfVec_ne_zero q)]

/-- The squared coordinates of `normalizedHopfToVec` sum to $1$. -/
theorem sum_sq_normalizedHopfToVec {k : ℕ} (q : QuatUnitSphere k) :
    ∑ j : Fin (3 * k), (normalizedHopfToVec q j) ^ 2 = 1 := by
  have hnorm : ‖WithLp.toLp 2 (normalizedHopfToVec q)‖ ^ 2 = 1 := by
    rw [norm_toLp_normalizedHopfToVec, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hnorm
  rw [← hnorm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]

/-- `normalizedHopfToVec` is constant on right $U(1)$-orbits under `quatU1Setoid`. -/
theorem normalizedHopfToVec_eq_of_rel {k : ℕ} {p q : QuatUnitSphere k}
    (h : (quatU1Setoid k).r p q) :
    normalizedHopfToVec p = normalizedHopfToVec q := by
  funext j; simp only [normalizedHopfToVec_apply, rawHopfVec_eq_of_rel h]

/-- `normalizedHopfToVec` is invariant under `QuatUnitSphere.mulUnitCircle`. -/
theorem normalizedHopfToVec_mul_unit {k : ℕ} (q : QuatUnitSphere k) {u : ℂ}
    (hu : Complex.normSq u = 1) :
    normalizedHopfToVec (QuatUnitSphere.mulUnitCircle q u hu) = normalizedHopfToVec q :=
  (normalizedHopfToVec_eq_of_rel (quatU1Setoid_rel.mpr ⟨u, hu, fun _ ↦ rfl⟩)).symm

/-- `normalizedHopfToVec` intertwines `QuatUnitSphere.mulJ` with negation. -/
@[simp, grind =]
theorem normalizedHopfToVec_mulJ {k : ℕ} (q : QuatUnitSphere k) :
    normalizedHopfToVec (QuatUnitSphere.mulJ q) = -normalizedHopfToVec q := by
  funext j
  simp only [normalizedHopfToVec_apply, rawHopfVec_mulJ, norm_neg, PiLp.neg_apply, Pi.neg_apply]
  ring

/-- Quotient descent of `normalizedHopfToVec` from `ComplexProjectiveQuat` into
$\mathbb{R}^{3k}$. -/
noncomputable def complexProjectiveQuatToVec {k : ℕ} (x : ComplexProjectiveQuat k) :
    Fin (3 * k) → ℝ :=
  Quotient.lift normalizedHopfToVec (fun _ _ h ↦ normalizedHopfToVec_eq_of_rel h) x

/-- Explicit `Quotient.lift` formula for `complexProjectiveQuatToVec`. -/
theorem complexProjectiveQuatToVec_def {k : ℕ} (x : ComplexProjectiveQuat k) :
    complexProjectiveQuatToVec x =
      Quotient.lift normalizedHopfToVec (fun _ _ h ↦ normalizedHopfToVec_eq_of_rel h) x := rfl

/-- Evaluating `complexProjectiveQuatToVec` on `ComplexProjectiveQuat.mk` yields
`normalizedHopfToVec`. -/
@[simp, grind =]
theorem complexProjectiveQuatToVec_mk {k : ℕ} (q : QuatUnitSphere k) :
    complexProjectiveQuatToVec (ComplexProjectiveQuat.mk q) = normalizedHopfToVec q := rfl

/-- The coordinatewise Hopf vector map `complexProjectiveQuatToVec` is continuous. -/
theorem continuous_complexProjectiveQuatToVec (k : ℕ) :
    Continuous (complexProjectiveQuatToVec : ComplexProjectiveQuat k → Fin (3 * k) → ℝ) :=
  ComplexProjectiveQuat.isQuotientMap_mk.continuous_iff.mpr (continuous_normalizedHopfToVec k)

/-- The squared coordinates of `complexProjectiveQuatToVec` sum to $1$. -/
@[simp]
theorem sum_sq_complexProjectiveQuatToVec {k : ℕ} (x : ComplexProjectiveQuat k) :
    ∑ j : Fin (3 * k), (complexProjectiveQuatToVec x j) ^ 2 = 1 := by
  induction x using ComplexProjectiveQuat.ind with
  | _ q => exact sum_sq_normalizedHopfToVec q

grind_pattern sum_sq_complexProjectiveQuatToVec => complexProjectiveQuatToVec x

/-- The Euclidean norm of `WithLp.toLp` of `complexProjectiveQuatToVec` is $1$. -/
@[simp, grind =]
theorem norm_toLp_complexProjectiveQuatToVec {k : ℕ} (x : ComplexProjectiveQuat k) :
    ‖WithLp.toLp 2 (complexProjectiveQuatToVec x)‖ = 1 := by
  induction x using ComplexProjectiveQuat.ind with
  | _ q => exact norm_toLp_normalizedHopfToVec q

/-- `complexProjectiveQuatToVec` intertwines `ComplexProjectiveQuat.involution` with negation. -/
@[simp, grind =]
theorem complexProjectiveQuatToVec_involution {k : ℕ} (x : ComplexProjectiveQuat k) :
    complexProjectiveQuatToVec (ComplexProjectiveQuat.involution x) =
      -complexProjectiveQuatToVec x := by
  induction x using ComplexProjectiveQuat.ind with
  | _ q => exact normalizedHopfToVec_mulJ q

end CoordinatewiseHopfMap

section InverseHopfHemisphereLift

open scoped Quaternion

/-- Northern-cap quaternion section
$\langle \sqrt{(1 + v_2^2)/2},\, 0,\, v_0 / \sqrt{2},\, v_1 / \sqrt{2} \rangle \in \mathbb{H}$
used to construct the hemisphere-gluing map $S^2 \to \mathbb{CP}^1$. -/
noncomputable def hopfNorthQuat (v : Fin 3 → ℝ) : ℍ :=
  ⟨Real.sqrt ((1 + v 2 ^ 2) / 2), 0, v 0 / Real.sqrt 2, v 1 / Real.sqrt 2⟩

/-- Explicit component formula for `hopfNorthQuat`. -/
theorem hopfNorthQuat_def (v : Fin 3 → ℝ) :
    hopfNorthQuat v =
      ⟨Real.sqrt ((1 + v 2 ^ 2) / 2), 0, v 0 / Real.sqrt 2, v 1 / Real.sqrt 2⟩ := rfl

/-- Real component of `hopfNorthQuat`. -/
@[simp, grind =]
theorem hopfNorthQuat_re (v : Fin 3 → ℝ) :
    (hopfNorthQuat v).re = Real.sqrt ((1 + v 2 ^ 2) / 2) := rfl

/-- $\mathbf{i}$-component of `hopfNorthQuat`. -/
@[simp, grind =]
theorem hopfNorthQuat_imI (v : Fin 3 → ℝ) : (hopfNorthQuat v).imI = 0 := rfl

/-- $\mathbf{j}$-component of `hopfNorthQuat`. -/
@[simp, grind =]
theorem hopfNorthQuat_imJ (v : Fin 3 → ℝ) : (hopfNorthQuat v).imJ = v 0 / Real.sqrt 2 := rfl

/-- $\mathbf{k}$-component of `hopfNorthQuat`. -/
@[simp, grind =]
theorem hopfNorthQuat_imK (v : Fin 3 → ℝ) : (hopfNorthQuat v).imK = v 1 / Real.sqrt 2 := rfl

/-- The northern-cap quaternion lift `hopfNorthQuat` is continuous on $\mathbb{R}^3$. -/
theorem continuous_hopfNorthQuat : Continuous hopfNorthQuat := by
  have hv : ∀ j : Fin 3, Continuous (fun v : Fin 3 → ℝ ↦ v j) := continuous_apply
  have htuple : Continuous (fun v : Fin 3 → ℝ ↦
      Quaternion.linearIsometryEquivTuple (hopfNorthQuat v)) := by
    rw [← (EuclideanSpace.equiv (Fin 4) ℝ).comp_continuous_iff, continuous_pi_iff]
    intro i
    fin_cases i
    · exact Real.continuous_sqrt.comp
        ((continuous_const.add ((hv 2).pow 2)).div_const 2)
    · exact continuous_const
    · exact (hv 0).div_const (Real.sqrt 2)
    · exact (hv 1).div_const (Real.sqrt 2)
  exact Quaternion.linearIsometryEquivTuple.symm.continuous.comp htuple

/-- For any unit vector $v \in S^2$ ($\sum_{i=0}^2 v_i^2 = 1$), `hopfNorthQuat` has unit
squared quaternion norm. -/
theorem normSq_hopfNorthQuat {v : Fin 3 → ℝ} (hv : ∑ i : Fin 3, v i ^ 2 = 1) :
    Quaternion.normSq (hopfNorthQuat v) = 1 := by
  have hv' : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    simpa [Fin.sum_univ_three, ← add_assoc] using hv
  have hnonneg : 0 ≤ (1 + v 2 ^ 2) / 2 := by positivity
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
  simp only [Quaternion.normSq_def', hopfNorthQuat_re, hopfNorthQuat_imI, hopfNorthQuat_imJ,
    hopfNorthQuat_imK, div_pow, Real.sq_sqrt hnonneg, h2]
  linarith

/-- Northern-cap quaternion lift from `AntipodalSphere 3` to `QuatUnitSphere 1` sending a unit
sphere point $y$ in $\mathbb{R}^3$ to `hopfNorthQuat` in $S(\mathbb{H}^1)$. -/
noncomputable def hopfNorthSphere (y : AntipodalSphere 3) : QuatUnitSphere 1 :=
  ⟨fun _ ↦ hopfNorthQuat y.1.ofLp, by
    simp [normSq_hopfNorthQuat (AntipodalSphere.sum_sq_val y)]⟩

/-- Explicit coordinate formula for `hopfNorthSphere`. -/
theorem hopfNorthSphere_def (y : AntipodalSphere 3) :
    (hopfNorthSphere y).1 = fun _ ↦ hopfNorthQuat y.1.ofLp := rfl

/-- Evaluating `hopfNorthSphere` at coordinate $r$ yields `hopfNorthQuat` on the underlying
coordinates of $y$. -/
@[simp, grind =]
theorem hopfNorthSphere_apply (y : AntipodalSphere 3) (r : Fin 1) :
    (hopfNorthSphere y).1 r = hopfNorthQuat y.1.ofLp := rfl

/-- The unit-sphere lift `hopfNorthSphere` is continuous. -/
theorem continuous_hopfNorthSphere : Continuous hopfNorthSphere := by
  refine Continuous.subtype_mk ?_ _
  rw [continuous_pi_iff]
  intro _
  refine continuous_hopfNorthQuat.comp ?_
  rw [continuous_pi_iff]
  intro i
  exact (EuclideanSpace.proj i).continuous.comp AntipodalSphere.continuous_val

/-- Along the equator $v_2 = 0$ of $S^2$, multiplying `hopfNorthQuat` at $-v$ on the right by
`quatJ` differs from `hopfNorthQuat` at $v$ by right multiplication by the unit complex scalar
$\langle v_0, v_1 \rangle \in U(1)$. -/
theorem hopfNorthQuat_neg_mul_quatJ_of_eq_zero {v : Fin 3 → ℝ}
    (hv : ∑ i : Fin 3, v i ^ 2 = 1) (hv2 : v 2 = 0) :
    hopfNorthQuat (-v) * quatJ = hopfNorthQuat v * ((⟨v 0, v 1⟩ : ℂ) : ℍ) := by
  have hv01 : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have hv' : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
      simpa [Fin.sum_univ_three, ← add_assoc] using hv
    rw [hv2] at hv'
    linarith
  have hsqrt : Real.sqrt ((1 + (0 : ℝ) ^ 2) / 2) = 1 / Real.sqrt 2 := by
    rw [sq, mul_zero, add_zero, Real.sqrt_div zero_le_one, Real.sqrt_one]
  let w₁ : ℂ := ⟨Real.sqrt ((1 + (-v) 2 ^ 2) / 2), (-v) 0 / Real.sqrt 2⟩
  let w₂ : ℂ := ⟨0, (-v) 1 / Real.sqrt 2⟩
  have hpair : hopfNorthQuat (-v) = complexPairToQuat w₁ w₂ := by
    ext <;> simp [w₁, w₂]
  have hmulJ : complexPairToQuat w₁ w₂ * quatJ =
      complexPairToQuat (Complex.I * w₁) (Complex.I * w₂) := by simp
  rw [hpair, hmulJ]
  ext <;> simp only [w₁, w₂, hopfNorthQuat_re, hopfNorthQuat_imI, hopfNorthQuat_imJ,
    hopfNorthQuat_imK, complexPairToQuat_re, complexPairToQuat_imI, complexPairToQuat_imJ,
    complexPairToQuat_imK, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Pi.neg_apply, hv2, neg_zero, hsqrt, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
    Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex]
  · ring
  · ring
  · linear_combination -(1 / Real.sqrt 2) * hv01
  · ring

/-- Along the equator $y_2 = 0$ of `AntipodalSphere 3`, the northern-cap class
`ComplexProjectiveQuat.mk` of `hopfNorthSphere` agrees with `ComplexProjectiveQuat.involution`
applied to the antipodal northern-cap class. -/
theorem hopfNorthSphere_equator_eq (y : AntipodalSphere 3) (hy2 : y.1 2 = 0) :
    ComplexProjectiveQuat.mk (hopfNorthSphere y) =
      ComplexProjectiveQuat.involution
        (ComplexProjectiveQuat.mk
          (hopfNorthSphere (Multiplicative.ofAdd (1 : ZMod 2) • y))) := by
  rw [ComplexProjectiveQuat.involution_mk, ComplexProjectiveQuat.mk_eq_mk_iff]
  have hy01 : (y.1 0) ^ 2 + (y.1 1) ^ 2 = 1 := by
    have hy' : (y.1 0) ^ 2 + (y.1 1) ^ 2 + (y.1 2) ^ 2 = 1 := by
      simpa [Fin.sum_univ_three, ← add_assoc] using AntipodalSphere.sum_sq_val y
    rw [hy2] at hy'
    linarith
  have hneg : (Multiplicative.ofAdd (1 : ZMod 2) • y).1.ofLp = -y.1.ofLp := by
    ext i
    simp [zmod2Sign_gen]
  refine ⟨⟨y.1 0, y.1 1⟩, by simpa [Complex.normSq_apply, sq] using hy01, fun _ ↦ ?_⟩
  simp only [QuatUnitSphere.mulJ_apply, hopfNorthSphere_apply, hneg]
  exact hopfNorthQuat_neg_mul_quatJ_of_eq_zero (AntipodalSphere.sum_sq_val y) hy2

/-- Explicit continuous $\mathbb{Z}/2\mathbb{Z}$-equivariant map $S^2 \to \mathbb{CP}^1$ from
`AntipodalSphere 3` to `ComplexProjectiveQuat 1`, defined by gluing the northern hemisphere lift
($0 \le y_2$) and `ComplexProjectiveQuat.involution` applied to the antipodal northern hemisphere
lift ($y_2 < 0$) along the equator $y_2 = 0$. -/
noncomputable def hopfInverseToComplexProjectiveQuat (y : AntipodalSphere 3) :
    ComplexProjectiveQuat 1 :=
  if 0 ≤ y.1 2 then
    ComplexProjectiveQuat.mk (hopfNorthSphere y)
  else
    ComplexProjectiveQuat.involution
      (ComplexProjectiveQuat.mk
        (hopfNorthSphere (Multiplicative.ofAdd (1 : ZMod 2) • y)))

/-- Explicit piecewise definitional formula for `hopfInverseToComplexProjectiveQuat`. -/
theorem hopfInverseToComplexProjectiveQuat_def (y : AntipodalSphere 3) :
    hopfInverseToComplexProjectiveQuat y =
      if 0 ≤ y.1 2 then
        ComplexProjectiveQuat.mk (hopfNorthSphere y)
      else
        ComplexProjectiveQuat.involution
          (ComplexProjectiveQuat.mk
            (hopfNorthSphere (Multiplicative.ofAdd (1 : ZMod 2) • y))) := rfl

/-- On the closed northern hemisphere $0 \le y_2$ of `AntipodalSphere 3`,
`hopfInverseToComplexProjectiveQuat` evaluates to `ComplexProjectiveQuat.mk` of
`hopfNorthSphere`. -/
theorem hopfInverseToComplexProjectiveQuat_of_nonneg {y : AntipodalSphere 3} (hy : 0 ≤ y.1 2) :
    hopfInverseToComplexProjectiveQuat y = ComplexProjectiveQuat.mk (hopfNorthSphere y) := by
  simp [hopfInverseToComplexProjectiveQuat, hy]

/-- On the open southern hemisphere $y_2 < 0$ of `AntipodalSphere 3`,
`hopfInverseToComplexProjectiveQuat` evaluates to `ComplexProjectiveQuat.involution` applied to
the antipodal northern-cap class. -/
theorem hopfInverseToComplexProjectiveQuat_of_lt_zero {y : AntipodalSphere 3} (hy : y.1 2 < 0) :
    hopfInverseToComplexProjectiveQuat y =
      ComplexProjectiveQuat.involution
        (ComplexProjectiveQuat.mk
          (hopfNorthSphere (Multiplicative.ofAdd (1 : ZMod 2) • y))) := by
  simp [hopfInverseToComplexProjectiveQuat, not_le_of_gt hy]

/-- The hemisphere-gluing map `hopfInverseToComplexProjectiveQuat` is continuous. -/
theorem continuous_hopfInverseToComplexProjectiveQuat :
    Continuous hopfInverseToComplexProjectiveQuat := by
  refine continuous_if_le continuous_const
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp AntipodalSphere.continuous_val)
    (ComplexProjectiveQuat.continuous_mk.comp continuous_hopfNorthSphere).continuousOn
    (ComplexProjectiveQuat.continuous_involution.comp
      (ComplexProjectiveQuat.continuous_mk.comp
        (continuous_hopfNorthSphere.comp
          (continuous_const_smul (Multiplicative.ofAdd (1 : ZMod 2)))))).continuousOn ?_
  intro y hy2
  exact hopfNorthSphere_equator_eq y hy2.symm

/-- `hopfInverseToComplexProjectiveQuat` intertwines the antipodal generator action on
`AntipodalSphere 3` with `ComplexProjectiveQuat.involution` on `ComplexProjectiveQuat 1`. -/
theorem hopfInverseToComplexProjectiveQuat_neg (y : AntipodalSphere 3) :
    hopfInverseToComplexProjectiveQuat (Multiplicative.ofAdd (1 : ZMod 2) • y) =
      ComplexProjectiveQuat.involution (hopfInverseToComplexProjectiveQuat y) := by
  have hdouble :
      Multiplicative.ofAdd (1 : ZMod 2) • (Multiplicative.ofAdd (1 : ZMod 2) • y) = y := by
    ext i
    simp [zmod2Sign_gen]
  have hcoord : (Multiplicative.ofAdd (1 : ZMod 2) • y).1 2 = -y.1 2 := by
    simp [zmod2Sign_gen]
  rcases lt_trichotomy 0 (y.1 2) with hpos | hzero | hneg
  · rw [hopfInverseToComplexProjectiveQuat_of_lt_zero (by linarith [hcoord]),
      hopfInverseToComplexProjectiveQuat_of_nonneg (le_of_lt hpos), hdouble]
  · rw [hopfInverseToComplexProjectiveQuat_of_nonneg (by linarith [hcoord]),
      hopfInverseToComplexProjectiveQuat_of_nonneg (le_of_eq hzero),
      hopfNorthSphere_equator_eq y hzero.symm, ComplexProjectiveQuat.involution_involution]
  · rw [hopfInverseToComplexProjectiveQuat_of_nonneg (by linarith [hcoord]),
      hopfInverseToComplexProjectiveQuat_of_lt_zero hneg,
      ComplexProjectiveQuat.involution_involution]

end InverseHopfHemisphereLift

section BundledEquivariantHopfMaps

/-- Bundled $\mathbb{Z}/2\mathbb{Z}$-equivariant quotient projection
$\mathbb{RP}^{4k-1} \to \mathbb{CP}^{2k-1}$ from `RealProjectiveOdd` to
`ComplexProjectiveQuat`. -/
noncomputable def realToComplexProjectiveQuatMap (k : ℕ) :
    EquivariantMap (Multiplicative (ZMod 2))
      (RealProjectiveOdd (2 * k)) (ComplexProjectiveQuat k) where
  toContinuousMap := ⟨realToComplexProjectiveQuat k, continuous_realToComplexProjectiveQuat k⟩
  map_smul' := realToComplexProjectiveQuat_smul k

/-- Underlying continuous map of `realToComplexProjectiveQuatMap`. -/
theorem realToComplexProjectiveQuatMap_def (k : ℕ) :
    (realToComplexProjectiveQuatMap k).toContinuousMap =
      ⟨realToComplexProjectiveQuat k, continuous_realToComplexProjectiveQuat k⟩ := rfl

/-- Evaluating `realToComplexProjectiveQuatMap` at $x$ yields `realToComplexProjectiveQuat`
applied to $x$. -/
@[simp, grind =]
theorem realToComplexProjectiveQuatMap_apply (k : ℕ) (x : RealProjectiveOdd (2 * k)) :
    realToComplexProjectiveQuatMap k x = realToComplexProjectiveQuat k x := rfl

/-- Underlying map $\mathbb{CP}^{2k-1} \to S^{3k-1}$ from `ComplexProjectiveQuat` to
`AntipodalSphere` induced by `complexProjectiveQuatToVec`. -/
noncomputable def complexProjectiveQuatSpherePt (k : ℕ) (x : ComplexProjectiveQuat k) :
    AntipodalSphere (3 * k) :=
  ⟨WithLp.toLp 2 (complexProjectiveQuatToVec x), by
    rw [AntipodalSphere.mem_sphere_iff_sum_sq]
    exact sum_sq_complexProjectiveQuatToVec x⟩

/-- Underlying Euclidean vector of `complexProjectiveQuatSpherePt`. -/
theorem complexProjectiveQuatSpherePt_def (k : ℕ) (x : ComplexProjectiveQuat k) :
    (complexProjectiveQuatSpherePt k x).1 = WithLp.toLp 2 (complexProjectiveQuatToVec x) := rfl

/-- Evaluating the $j$-th coordinate of `complexProjectiveQuatSpherePt` yields
`complexProjectiveQuatToVec`. -/
@[simp, grind =]
theorem complexProjectiveQuatSpherePt_apply (k : ℕ) (x : ComplexProjectiveQuat k)
    (j : Fin (3 * k)) :
    (complexProjectiveQuatSpherePt k x).1 j = complexProjectiveQuatToVec x j := rfl

/-- Bundled $\mathbb{Z}/2\mathbb{Z}$-equivariant coordinatewise Hopf map
$\mathbb{CP}^{2k-1} \to S^{3k-1}$ from `ComplexProjectiveQuat` to `AntipodalSphere`, ordered in
component-major index order via `finProdFinEquiv`. -/
noncomputable def complexProjectiveQuatToSphere (k : ℕ) :
    EquivariantMap (Multiplicative (ZMod 2))
      (ComplexProjectiveQuat k) (AntipodalSphere (3 * k)) where
  toContinuousMap :=
    ⟨complexProjectiveQuatSpherePt k, by
      refine Continuous.subtype_mk ?_ _
      rw [← (EuclideanSpace.equiv (Fin (3 * k)) ℝ).comp_continuous_iff]
      exact continuous_complexProjectiveQuatToVec k⟩
  map_smul' g x := by
    rcases eq_or_ne g 1 with rfl | hg
    · simp
    · rw [eq_ofAdd_one_of_ne_one hg]
      ext j
      simp [ComplexProjectiveQuat.gen_smul, zmod2Sign_gen]

/-- Pointwise evaluation formula for `complexProjectiveQuatToSphere` as
`complexProjectiveQuatSpherePt`. -/
theorem complexProjectiveQuatToSphere_def (k : ℕ) (x : ComplexProjectiveQuat k) :
    complexProjectiveQuatToSphere k x = complexProjectiveQuatSpherePt k x := rfl

/-- Evaluating the $j$-th coordinate of `complexProjectiveQuatToSphere` yields
`complexProjectiveQuatToVec`. -/
@[simp, grind =]
theorem complexProjectiveQuatToSphere_apply (k : ℕ) (x : ComplexProjectiveQuat k)
    (j : Fin (3 * k)) :
    (complexProjectiveQuatToSphere k x).1 j = complexProjectiveQuatToVec x j := rfl

/-- Bundled $\mathbb{Z}/2\mathbb{Z}$-equivariant Hopf map $\mathbb{CP}^1 \to S^2$ from
`ComplexProjectiveQuat 1` to `AntipodalSphere 3`. -/
noncomputable def hopfEquivariantMap :
    EquivariantMap (Multiplicative (ZMod 2)) (ComplexProjectiveQuat 1) (AntipodalSphere 3) :=
  complexProjectiveQuatToSphere 1

/-- Explicit specialization formula for `hopfEquivariantMap`. -/
theorem hopfEquivariantMap_def : hopfEquivariantMap = complexProjectiveQuatToSphere 1 := rfl

/-- Evaluating the $j$-th coordinate of `hopfEquivariantMap` yields
`complexProjectiveQuatToVec`. -/
@[simp, grind =]
theorem hopfEquivariantMap_apply (x : ComplexProjectiveQuat 1) (j : Fin 3) :
    (hopfEquivariantMap x).1 j = complexProjectiveQuatToVec x j := rfl

/-- Bundled $\mathbb{Z}/2\mathbb{Z}$-equivariant hemisphere-gluing map $S^2 \to \mathbb{CP}^1$
from `AntipodalSphere 3` to `ComplexProjectiveQuat 1`. -/
noncomputable def hopfInverseEquivariantMap :
    EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere 3) (ComplexProjectiveQuat 1) where
  toContinuousMap :=
    ⟨hopfInverseToComplexProjectiveQuat, continuous_hopfInverseToComplexProjectiveQuat⟩
  map_smul' g y := by
    rcases eq_or_ne g 1 with rfl | hg
    · simp
    · rw [eq_ofAdd_one_of_ne_one hg, ComplexProjectiveQuat.gen_smul]
      exact hopfInverseToComplexProjectiveQuat_neg y

/-- Underlying continuous map of `hopfInverseEquivariantMap`. -/
theorem hopfInverseEquivariantMap_def :
    hopfInverseEquivariantMap.toContinuousMap =
      ⟨hopfInverseToComplexProjectiveQuat, continuous_hopfInverseToComplexProjectiveQuat⟩ := rfl

/-- Evaluating `hopfInverseEquivariantMap` at $y$ yields `hopfInverseToComplexProjectiveQuat`. -/
@[simp, grind =]
theorem hopfInverseEquivariantMap_apply (y : AntipodalSphere 3) :
    hopfInverseEquivariantMap y = hopfInverseToComplexProjectiveQuat y := rfl

/-- On the closed northern hemisphere $0 \le y_2$ of `AntipodalSphere 3`,
`hopfInverseEquivariantMap` evaluates to `ComplexProjectiveQuat.mk` of `hopfNorthSphere`. -/
theorem hopfInverseEquivariantMap_of_nonneg {y : AntipodalSphere 3} (hy : 0 ≤ y.1 2) :
    hopfInverseEquivariantMap y = ComplexProjectiveQuat.mk (hopfNorthSphere y) :=
  hopfInverseToComplexProjectiveQuat_of_nonneg hy

/-- On the open southern hemisphere $y_2 < 0$ of `AntipodalSphere 3`,
`hopfInverseEquivariantMap` evaluates to `ComplexProjectiveQuat.involution` applied to the
antipodal northern-cap class. -/
theorem hopfInverseEquivariantMap_of_lt_zero {y : AntipodalSphere 3} (hy : y.1 2 < 0) :
    hopfInverseEquivariantMap y =
      ComplexProjectiveQuat.involution
        (ComplexProjectiveQuat.mk
          (hopfNorthSphere (Multiplicative.ofAdd (1 : ZMod 2) • y))) :=
  hopfInverseToComplexProjectiveQuat_of_lt_zero hy

end BundledEquivariantHopfMaps
