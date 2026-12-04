module

public import PaperLib.Algebra.ClusterScattering.MutationInvariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cluster Cones, Facets, and Piecewise-Linear $c$-Vector Mutation

We define the open cluster cones `clusterCone d B₀ w` and facets `clusterFacet d B₀ w i`
associated to a mutation word `w`, establish their nonemptiness and boundary sign properties,
provide mutation-invariance transport wrappers for `canonicalDiagram`, and prove the
piecewise-linear transformation law `cMatrix_cons_eq_mutPrimal` relating $c$-vectors along
`k :: u` to those along `u` for the mutated exchange matrix `squareMatrixMutation B₀ k`.

## Main declarations

- `TauCeti.ratRow`, `TauCeti.clusterCone`, `TauCeti.clusterFacet`, `TauCeti.absVec`
- `TauCeti.clusterCone_nonempty`, `TauCeti.clusterFacet_nonempty`,
  `TauCeti.isPrimVec_absVec_cMatrix`, `TauCeti.cVec_eq_sign_smul_absVec`,
  `TauCeti.dotQ_absVec_eq_zero_iff`, `TauCeti.absVec_eq_single_iff`
- `TauCeti.facet_ek_sign_of_cone_ek_sign`, `TauCeti.exists_ek_sign_of_cone_const`
- `TauCeti.canonicalDiagram_eval_eq_of_mut_neg_eq`,
  `TauCeti.canonicalDiagram_eval_eq_of_mut_pos_eq`,
  `TauCeti.logMap_crossing_of_mut_neg`, `TauCeti.logMap_crossing_of_mut_pos`,
  `TauCeti.logMap_initWall_coeff_single_ne_zero`
- `TauCeti.mutPrimalByBool`, `TauCeti.cMatrix_cons_eq_mutPrimal`
-/

namespace TauCeti

section ClusterConeSection

/-! ### 1. Cluster Cones, Facets, Dual Coordinates, and Primitive Vectors -/

public section

/-- The `i`-th row of an integer matrix `C`, cast to `ℚ`. -/
def ratRow {I : Type*} (C : Matrix I I ℤ) (i : I) : I → ℚ :=
  fun j ↦ (C i j : ℚ)

/-- Entrywise evaluation of `ratRow C i`. -/
@[simp] theorem ratRow_apply {I : Type*} (C : Matrix I I ℤ) (i j : I) :
    ratRow C i j = (C i j : ℚ) := by rfl

/-- The open dual cluster cone associated to mutation word `w`. -/
def clusterCone {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℤ) (B₀ : Matrix I I ℤ) (w : List I) : Set (I → ℚ) :=
  {q | ∀ i : I, 0 < weightedDotQ d (ratRow (ySeedAtWord B₀ w).cMatrix i) q}

/-- Membership characterization of the open dual cluster cone `clusterCone d B₀ w`. -/
theorem mem_clusterCone_iff {I : Type*} [Fintype I] [DecidableEq I]
    {d : I → ℤ} {B₀ : Matrix I I ℤ} {w : List I} {q : I → ℚ} :
    q ∈ clusterCone d B₀ w ↔
      ∀ i : I, 0 < weightedDotQ d (ratRow (ySeedAtWord B₀ w).cMatrix i) q := by rfl

/-- The open `i`-th facet of the dual cluster cone associated to mutation word `w`. -/
def clusterFacet {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℤ) (B₀ : Matrix I I ℤ) (w : List I) (i : I) : Set (I → ℚ) :=
  {q | weightedDotQ d (ratRow (ySeedAtWord B₀ w).cMatrix i) q = 0 ∧
    ∀ r : I, r ≠ i → 0 < weightedDotQ d (ratRow (ySeedAtWord B₀ w).cMatrix r) q}

/-- Membership characterization of the open `i`-th facet `clusterFacet d B₀ w i`. -/
theorem mem_clusterFacet_iff {I : Type*} [Fintype I] [DecidableEq I]
    {d : I → ℤ} {B₀ : Matrix I I ℤ} {w : List I} {i : I} {q : I → ℚ} :
    q ∈ clusterFacet d B₀ w i ↔
      weightedDotQ d (ratRow (ySeedAtWord B₀ w).cMatrix i) q = 0 ∧
      ∀ r : I, r ≠ i → 0 < weightedDotQ d (ratRow (ySeedAtWord B₀ w).cMatrix r) q := by rfl

/-- Coordinatewise absolute value of an integer vector. -/
def absVec {I : Type*} (c : I → ℤ) : I → ℕ :=
  fun j ↦ (c j).natAbs

/-- Coordinatewise evaluation of `absVec c`. -/
@[simp] theorem absVec_apply {I : Type*} (c : I → ℤ) (j : I) :
    absVec c j = (c j).natAbs := by rfl

end

private noncomputable def dualOfCoord {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℤ) (B₀ : Matrix I I ℤ) (w : List I) (v : I → ℚ) : I → ℚ :=
  let G : Matrix I I ℤ := ((ySeedAtWord B₀ w).cMatrix)⁻¹
  fun j ↦ (d j : ℚ)⁻¹ * ∑ r : I, (G j r : ℚ) * v r

private theorem weightedDotQ_dualOfCoord {I : Type*} [Fintype I] [DecidableEq I]
    {d : I → ℤ} (hd : ∀ i, 0 < d i) (B₀ : Matrix I I ℤ) (w : List I)
    (v : I → ℚ) (i : I) :
    weightedDotQ d (ratRow (ySeedAtWord B₀ w).cMatrix i) (dualOfCoord d B₀ w v) = v i := by
  let C := (ySeedAtWord B₀ w).cMatrix
  let G := C⁻¹
  have hCG : C * G = 1 := Matrix.mul_nonsing_inv C (isUnit_det_cMatrix_ySeedAtWord B₀ w)
  have h1 : weightedDotQ d (ratRow C i) (dualOfCoord d B₀ w v) =
      ∑ j : I, (C i j : ℚ) * ∑ r : I, (G j r : ℚ) * v r := by
    rw [weightedDotQ_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdj : (d j : ℚ) ≠ 0 := by exact_mod_cast (hd j).ne'
    dsimp only [ratRow, dualOfCoord, C, G]
    field_simp [hdj]
  rw [h1]
  have h2 : ∑ j : I, (C i j : ℚ) * ∑ r : I, (G j r : ℚ) * v r =
      ∑ r : I, (∑ j : I, (C i j : ℚ) * (G j r : ℚ)) * v r := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h2]
  have hEntry : ∀ r : I,
      ∑ j : I, (C i j : ℚ) * (G j r : ℚ) = if i = r then 1 else 0 := fun r ↦ by
    have hZ : ∑ j : I, C i j * G j r = if i = r then 1 else 0 := by
      have h := congr_fun (congr_fun hCG i) r
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    have hQ : ((∑ j : I, C i j * G j r : ℤ) : ℚ) =
        ((if i = r then (1 : ℤ) else 0 : ℤ) : ℚ) := by
      exact_mod_cast hZ
    simpa [Int.cast_sum, Int.cast_mul] using hQ
  simp [hEntry]

private theorem dualOfCoord_eval {I : Type*} [Fintype I] [DecidableEq I]
    {d : I → ℤ} (hd : ∀ i, 0 < d i) (B₀ : Matrix I I ℤ) (w : List I) (q : I → ℚ) :
    dualOfCoord d B₀ w
      (fun r ↦ weightedDotQ d (ratRow (ySeedAtWord B₀ w).cMatrix r) q) = q := by
  let C := (ySeedAtWord B₀ w).cMatrix
  let G := C⁻¹
  have hGC : G * C = 1 := Matrix.nonsing_inv_mul C (isUnit_det_cMatrix_ySeedAtWord B₀ w)
  ext j
  dsimp only [dualOfCoord, C, G]
  have hswap : ∑ r : I, (G j r : ℚ) * weightedDotQ d (ratRow C r) q =
      ∑ m : I, (∑ r : I, (G j r : ℚ) * (C r m : ℚ)) * ((d m : ℚ) * q m) := by
    simp_rw [weightedDotQ_def, ratRow_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hswap]
  have hEntry : ∀ m : I,
      ∑ r : I, (G j r : ℚ) * (C r m : ℚ) = if j = m then 1 else 0 := fun m ↦ by
    have hZ : ∑ r : I, G j r * C r m = if j = m then 1 else 0 := by
      have h := congr_fun (congr_fun hGC j) m
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    have hQ : ((∑ r : I, G j r * C r m : ℤ) : ℚ) =
        ((if j = m then (1 : ℤ) else 0 : ℤ) : ℚ) := by
      exact_mod_cast hZ
    simpa [Int.cast_sum, Int.cast_mul] using hQ
  have hdj : (d j : ℚ) ≠ 0 := by exact_mod_cast (hd j).ne'
  simp [hEntry, ← mul_assoc, inv_mul_cancel₀ hdj]

/-- For positive weights `d`, the open dual cluster cone `clusterCone d B₀ w` is nonempty. -/
public theorem clusterCone_nonempty {I : Type*} [Fintype I] [DecidableEq I]
    {d : I → ℤ} (hd : ∀ i, 0 < d i) (B₀ : Matrix I I ℤ) (w : List I) :
    (clusterCone d B₀ w).Nonempty :=
  ⟨dualOfCoord d B₀ w (fun _ ↦ 1), fun i ↦ by
    rw [weightedDotQ_dualOfCoord hd B₀ w]; exact zero_lt_one⟩

/-- For positive weights `d`, every open facet `clusterFacet d B₀ w i` is nonempty. -/
public theorem clusterFacet_nonempty {I : Type*} [Fintype I] [DecidableEq I]
    {d : I → ℤ} (hd : ∀ i, 0 < d i) (B₀ : Matrix I I ℤ) (w : List I) (i : I) :
    (clusterFacet d B₀ w i).Nonempty :=
  ⟨dualOfCoord d B₀ w (fun r ↦ if r = i then 0 else 1), by
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [weightedDotQ_dualOfCoord hd B₀ w]; simp
    · rw [weightedDotQ_dualOfCoord hd B₀ w]; simp [hr]⟩

/-- The coordinatewise absolute value of any $c$-vector `(ySeedAtWord B₀ w).cMatrix i` is
primitive. -/
public theorem isPrimVec_absVec_cMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (w : List I) (i : I) :
    IsPrimVec (absVec ((ySeedAtWord B₀ w).cMatrix i)) := by
  let C := (ySeedAtWord B₀ w).cMatrix
  let G := C⁻¹
  have hCG : C * G = 1 := Matrix.mul_nonsing_inv C (isUnit_det_cMatrix_ySeedAtWord B₀ w)
  refine ⟨fun h0 ↦ ySeedAtWord_cMatrix_ne_zero B₀ w i ?_, ?_⟩
  · ext j
    have hj : (C i j).natAbs = 0 := congr_fun h0 j
    exact Int.natAbs_eq_zero.mp hj
  · set g : ℕ := Finset.univ.gcd (absVec (C i))
    have hdvd_entry : ∀ j : I, (g : ℤ) ∣ C i j := fun j ↦ by
      have hnat : g ∣ (C i j).natAbs := Finset.gcd_dvd (Finset.mem_univ j)
      have hZ : (g : ℤ) ∣ ((C i j).natAbs : ℤ) := by exact_mod_cast hnat
      exact Int.dvd_natAbs.mp hZ
    have hdvd_sum : (g : ℤ) ∣ ∑ j : I, C i j * G j i :=
      Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (hdvd_entry j) _
    have hsum1 : ∑ j : I, C i j * G j i = 1 := by
      have h := congr_fun (congr_fun hCG i) i
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    rw [hsum1] at hdvd_sum
    exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hdvd_sum)

/-- A nonzero sign-coherent integer vector factors as its tropical sign times its coordinatewise
absolute value. -/
public theorem cVec_eq_sign_smul_absVec {I : Type*} [Fintype I]
    {c : I → ℤ} (hne : c ≠ 0) (hsc : IsSignCoherentVec c) :
    c = cVectorSign c • toIntVec (absVec c) := by
  rcases isSignCoherentVec_iff.mp hsc with hpos | hneg
  · have hex : ∃ j : I, 0 < c j := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      exact ⟨j, lt_of_le_of_ne (hpos j) (Ne.symm hj)⟩
    rw [cVectorSign_eq_one_iff.mpr hex, one_smul]
    ext j; rw [toIntVec_apply]; exact (Int.natAbs_of_nonneg (hpos j)).symm
  · rw [cVectorSign_eq_neg_one_iff.mpr hneg]
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul, toIntVec_apply, absVec_apply]
    have h := Int.ofNat_natAbs_of_nonpos (hneg j)
    omega

private theorem ratRow_eq_sign_smul_toRatVec {I : Type*} [Fintype I]
    {C : Matrix I I ℤ} {i : I} (hne : C i ≠ 0) (hsc : IsSignCoherentVec (C i)) :
    ratRow C i = (cVectorSign (C i) : ℚ) • toRatVec (absVec (C i)) := by
  have h := cVec_eq_sign_smul_absVec hne hsc
  ext j
  have hj := congr_fun h j
  simp only [Pi.smul_apply, smul_eq_mul, toIntVec_apply] at hj
  simp only [ratRow_apply, Pi.smul_apply, smul_eq_mul, toRatVec_apply]
  exact_mod_cast hj

private theorem weightedDotQ_ratRow_eq_sign_dotQ {I : Type*} [Fintype I]
    (d : I → ℤ) {C : Matrix I I ℤ} {i : I} (hne : C i ≠ 0) (hsc : IsSignCoherentVec (C i))
    (q : I → ℚ) :
    weightedDotQ d (ratRow C i) q = (cVectorSign (C i) : ℚ) * dotQ d (absVec (C i)) q := by
  rw [ratRow_eq_sign_smul_toRatVec hne hsc, weightedDotQ_smul_left, weightedDotQ_toRatVec]

/-- For a nonzero sign-coherent row `C i`, orthogonality to `absVec (C i)` is equivalent to
orthogonality to `ratRow C i` under the `d`-weighted pairing. -/
public theorem dotQ_absVec_eq_zero_iff {I : Type*} [Fintype I]
    (d : I → ℤ) {C : Matrix I I ℤ} {i : I} (hne : C i ≠ 0) (hsc : IsSignCoherentVec (C i))
    (q : I → ℚ) :
    dotQ d (absVec (C i)) q = 0 ↔ weightedDotQ d (ratRow C i) q = 0 := by
  rw [weightedDotQ_ratRow_eq_sign_dotQ d hne hsc]
  have hs : (cVectorSign (C i) : ℚ) ≠ 0 := by
    rcases cVectorSign_eq_one_or_neg_one (C i) with h | h <;> simp [h]
  simp [hs]

/-- A sign-coherent vector has coordinatewise absolute value `Pi.single k 1` if and only if it
equals `Pi.single k 1` or `-Pi.single k 1`. -/
public theorem absVec_eq_single_iff {I : Type*} [DecidableEq I] {c : I → ℤ} {k : I}
    (hsc : IsSignCoherentVec c) :
    absVec c = Pi.single k 1 ↔ c = Pi.single k 1 ∨ c = -Pi.single k 1 := by
  constructor
  · intro h
    rcases isSignCoherentVec_iff.mp hsc with hpos | hneg
    · left; ext j
      have hj := congr_fun h j
      have habs := Int.natAbs_of_nonneg (hpos j)
      by_cases hjk : j = k
      · subst hjk
        simp only [absVec_apply, Pi.single_eq_same] at hj
        simp only [Pi.single_eq_same]; omega
      · simp only [absVec_apply, Pi.single_eq_of_ne hjk] at hj
        simp only [Pi.single_eq_of_ne hjk]; omega
    · right; ext j
      have hj := congr_fun h j
      have habs := Int.ofNat_natAbs_of_nonpos (hneg j)
      by_cases hjk : j = k
      · subst hjk; simp only [absVec_apply, Pi.single_eq_same] at hj
        simp only [Pi.neg_apply, Pi.single_eq_same]; omega
      · simp only [absVec_apply, Pi.single_eq_of_ne hjk] at hj
        simp only [Pi.neg_apply, Pi.single_eq_of_ne hjk, neg_zero]; omega
  · rintro (rfl | rfl) <;> ext j <;> by_cases hjk : j = k <;> simp [absVec_apply, hjk]

/-- Scaling a nonnegative integer vector by `1` or `-1` produces a sign-coherent vector. -/
public theorem isSignCoherentVec_sign_smul_nat {I : Type*} (s : ℤ) (hs : s = 1 ∨ s = -1)
    (a : I → ℕ) : IsSignCoherentVec (s • toIntVec a) := by
  rw [isSignCoherentVec_iff]
  rcases hs with rfl | rfl
  · left; intro j; simp [toIntVec_apply]
  · right; intro j; simp [toIntVec_apply]

/-- Taking coordinatewise absolute values recovers `a : I → ℕ` after scaling `toIntVec a` by `1`
or `-1`. -/
public theorem absVec_sign_smul_nat {I : Type*} (s : ℤ) (hs : s = 1 ∨ s = -1) (a : I → ℕ) :
    absVec (s • toIntVec a) = a := by
  ext j; rcases hs with rfl | rfl <;> simp [absVec_apply, toIntVec_apply]

/-- Every nonzero exponent vector `a : I → ℕ` has total degree at least `1`. -/
public theorem expDeg_pos_of_ne_zero {I : Type*} [Fintype I] {a : I → ℕ} (ha : a ≠ 0) :
    1 ≤ expDeg a := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
  rw [expDeg_def]
  have h1 : 1 ≤ a j := Nat.pos_of_ne_zero hj
  exact le_trans h1
    (Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))

private theorem exists_inv_ne_zero_of_ne_pm_single {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (w : List I) {i k : I}
    (hne1 : (ySeedAtWord B₀ w).cMatrix i ≠ Pi.single k 1)
    (hne2 : (ySeedAtWord B₀ w).cMatrix i ≠ -Pi.single k 1) :
    ∃ r : I, r ≠ i ∧ ((ySeedAtWord B₀ w).cMatrix)⁻¹ k r ≠ 0 := by
  set C := (ySeedAtWord B₀ w).cMatrix
  set G := C⁻¹
  have hGC : G * C = 1 := Matrix.nonsing_inv_mul C (isUnit_det_cMatrix_ySeedAtWord B₀ w)
  by_contra hall; push Not at hall
  have hprod : ∀ m : I, G k i * C i m = if k = m then 1 else 0 := fun m ↦ by
    have h := congr_fun (congr_fun hGC k) m
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    rw [Finset.sum_eq_single i] at h
    · exact h
    · intro r _ hri; rw [hall r hri, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hkk := hprod k
  simp only [↓reduceIte] at hkk
  have hunit : G k i = 1 ∨ G k i = -1 := by
    have hmul : (G k i).natAbs * (C i k).natAbs = 1 := by
      have := congrArg Int.natAbs hkk
      simpa [Int.natAbs_mul] using this
    have hg1 : (G k i).natAbs = 1 := Nat.eq_one_of_mul_eq_one_right hmul
    rcases Int.natAbs_eq (G k i) with h | h <;> omega
  rcases hunit with hg | hg
  · apply hne1; ext m
    have hm := hprod m; rw [hg, one_mul] at hm
    by_cases hmk : m = k
    · subst hmk; simpa using hm
    · simp only [Ne.symm hmk, ↓reduceIte] at hm; simp [hmk, hm]
  · apply hne2; ext m
    have hm := hprod m; rw [hg, neg_one_mul] at hm
    by_cases hmk : m = k
    · subst hmk; simp only [↓reduceIte] at hm
      simp only [Pi.neg_apply, Pi.single_eq_same]; omega
    · simp only [Ne.symm hmk, ↓reduceIte] at hm
      simp only [Pi.neg_apply, Pi.single_eq_of_ne hmk, neg_zero]; omega

/-- If the `k`-th coordinate has constant strict sign `ε` on `clusterCone d B₀ w` and the `i`-th
$c$-vector is not `±Pi.single k 1`, then the `k`-th coordinate keeps the same strict sign `ε` on
the open facet `clusterFacet d B₀ w i`. -/
public theorem facet_ek_sign_of_cone_ek_sign {I : Type*} [Fintype I] [DecidableEq I]
    {d : I → ℤ} (hd : ∀ i, 0 < d i) (B₀ : Matrix I I ℤ) (w : List I) {i k : I}
    {ε : Bool}
    (hcone : ∀ q ∈ clusterCone d B₀ w, if ε then 0 < q k else q k < 0)
    (hne1 : (ySeedAtWord B₀ w).cMatrix i ≠ Pi.single k 1)
    (hne2 : (ySeedAtWord B₀ w).cMatrix i ≠ -Pi.single k 1)
    {q₀ : I → ℚ} (hq₀ : q₀ ∈ clusterFacet d B₀ w i) :
    if ε then 0 < q₀ k else q₀ k < 0 := by
  let C := (ySeedAtWord B₀ w).cMatrix
  let G := C⁻¹
  have hdk : (0 : ℚ) < (d k : ℚ) := by exact_mod_cast hd k
  have hG_sign : ∀ r : I, if ε then 0 ≤ G k r else G k r ≤ 0 := by
    intro r
    cases ε
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_contra hpos; push Not at hpos
      let M : ℚ := (∑ s ∈ Finset.univ.erase r, |(G k s : ℚ)|) + 1
      let v : I → ℚ := fun s ↦ if s = r then M else 1
      have hM_pos : 0 < M := by
        have hnn : 0 ≤ ∑ s ∈ Finset.univ.erase r, |(G k s : ℚ)| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      have hmem : dualOfCoord d B₀ w v ∈ clusterCone d B₀ w := fun s ↦ by
        rw [weightedDotQ_dualOfCoord hd B₀ w]
        by_cases hsr : s = r <;> simp [v, hsr, hM_pos]
      have hlt := hcone _ hmem
      simp only [Bool.false_eq_true, ↓reduceIte, dualOfCoord] at hlt
      have hsum_pos : 0 < ∑ s : I, (G k s : ℚ) * v s := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        have hrest : ∑ s ∈ Finset.univ.erase r, (G k s : ℚ) * v s =
            ∑ s ∈ Finset.univ.erase r, (G k s : ℚ) :=
          Finset.sum_congr rfl fun s hs ↦ by simp [v, (Finset.mem_erase.mp hs).1]
        rw [hrest]; simp only [v, ↓reduceIte]
        have h1 : (1 : ℚ) ≤ (G k r : ℚ) := by exact_mod_cast hpos
        have h2 : -(∑ s ∈ Finset.univ.erase r, |(G k s : ℚ)|) ≤
            ∑ s ∈ Finset.univ.erase r, (G k s : ℚ) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_le_sum fun s _ ↦ neg_abs_le (G k s : ℚ)
        nlinarith
      have hprod_pos : 0 < (d k : ℚ)⁻¹ * ∑ s : I, (G k s : ℚ) * v s :=
        mul_pos (inv_pos.mpr hdk) hsum_pos
      linarith
    · simp only [↓reduceIte]
      by_contra hneg; push Not at hneg
      let M : ℚ := (∑ s ∈ Finset.univ.erase r, |(G k s : ℚ)|) + 1
      let v : I → ℚ := fun s ↦ if s = r then M else 1
      have hM_pos : 0 < M := by
        have hnn : 0 ≤ ∑ s ∈ Finset.univ.erase r, |(G k s : ℚ)| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      have hmem : dualOfCoord d B₀ w v ∈ clusterCone d B₀ w := fun s ↦ by
        rw [weightedDotQ_dualOfCoord hd B₀ w]
        by_cases hsr : s = r <;> simp [v, hsr, hM_pos]
      have hgt := hcone _ hmem
      simp only [↓reduceIte, dualOfCoord] at hgt
      have hsum_neg : ∑ s : I, (G k s : ℚ) * v s < 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        have hrest : ∑ s ∈ Finset.univ.erase r, (G k s : ℚ) * v s =
            ∑ s ∈ Finset.univ.erase r, (G k s : ℚ) :=
          Finset.sum_congr rfl fun s hs ↦ by simp [v, (Finset.mem_erase.mp hs).1]
        rw [hrest]; simp only [v, ↓reduceIte]
        have h1 : (G k r : ℚ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        have h2 : ∑ s ∈ Finset.univ.erase r, (G k s : ℚ) ≤
            ∑ s ∈ Finset.univ.erase r, |(G k s : ℚ)| :=
          Finset.sum_le_sum fun s _ ↦ le_abs_self (G k s : ℚ)
        nlinarith
      have hprod_neg : (d k : ℚ)⁻¹ * ∑ s : I, (G k s : ℚ) * v s < 0 :=
        mul_neg_of_pos_of_neg (inv_pos.mpr hdk) hsum_neg
      linarith
  obtain ⟨r₀, hr₀i, hGr₀⟩ := exists_inv_ne_zero_of_ne_pm_single B₀ w hne1 hne2
  have hq₀_eq := congr_fun (dualOfCoord_eval hd B₀ w q₀) k
  rw [← hq₀_eq]
  dsimp only [dualOfCoord]
  cases ε
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hsum_neg : ∑ r : I, (G k r : ℚ) * weightedDotQ d (ratRow C r) q₀ < 0 := by
      have hsum_pos : 0 < ∑ r : I, (-(G k r : ℚ)) * weightedDotQ d (ratRow C r) q₀ := by
        refine Finset.sum_pos' (fun r _ ↦ ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
        · by_cases hri : r = i
          · rw [hri, hq₀.1, mul_zero]
          · have hle := hG_sign r; simp only [Bool.false_eq_true, ↓reduceIte] at hle
            have hleQ : (G k r : ℚ) ≤ 0 := by exact_mod_cast hle
            exact mul_nonneg (by linarith) (hq₀.2 r hri).le
        · have hle := hG_sign r₀; simp only [Bool.false_eq_true, ↓reduceIte] at hle
          have hltQ : (G k r₀ : ℚ) < 0 := by
            exact_mod_cast lt_of_le_of_ne hle hGr₀
          exact mul_pos (by linarith) (hq₀.2 r₀ hr₀i)
      have hneg : -(∑ r : I, (G k r : ℚ) * weightedDotQ d (ratRow C r) q₀) =
          ∑ r : I, (-(G k r : ℚ)) * weightedDotQ d (ratRow C r) q₀ := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      linarith
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hdk) hsum_neg
  · simp only [↓reduceIte]
    have hsum_pos : 0 < ∑ r : I, (G k r : ℚ) * weightedDotQ d (ratRow C r) q₀ := by
      refine Finset.sum_pos' (fun r _ ↦ ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
      · by_cases hri : r = i
        · rw [hri, hq₀.1, mul_zero]
        · have hge := hG_sign r; simp only [↓reduceIte] at hge
          have hgeQ : (0 : ℚ) ≤ (G k r : ℚ) := by exact_mod_cast hge
          exact mul_nonneg hgeQ (hq₀.2 r hri).le
      · have hge := hG_sign r₀; simp only [↓reduceIte] at hge
        have hgtQ : (0 : ℚ) < (G k r₀ : ℚ) := by
          exact_mod_cast lt_of_le_of_ne hge (Ne.symm hGr₀)
        exact mul_pos hgtQ (hq₀.2 r₀ hr₀i)
    exact mul_pos (inv_pos.mpr hdk) hsum_pos

/-! ### 2. Sign Coherence of `e_k` on Cluster Cones and Mutation-Invariance Wrappers -/

/-- If the degree-`1` canonical scattering diagram is constant across `clusterCone d B₀ w`, then
the `k`-th coordinate has a constant strict sign on `clusterCone d B₀ w`. -/
public theorem exists_ek_sign_of_cone_const {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (w : List I) (k : I)
    (hconst : ∀ {q₁ q₂ : I → ℚ},
      q₁ ∈ clusterCone d B₀ w → q₂ ∈ clusterCone d B₀ w →
      (hq₁ : ∀ a ∈ primVecs I 1, dotQ d a q₁ ≠ 0) →
      (hq₂ : ∀ a ∈ primVecs I 1, dotQ d a q₂ ≠ 0) →
      (canonicalDiagram hB₀ hU 1).eval (chamberOfPoint (primVecs I 1) d hq₁) =
        (canonicalDiagram hB₀ hU 1).eval (chamberOfPoint (primVecs I 1) d hq₂)) :
    ∃ ε : Bool, ∀ q ∈ clusterCone d B₀ w, if ε then 0 < q k else q k < 0 := by
  classical
  have hdk : (0 : ℚ) < (d k : ℚ) := by exact_mod_cast hB₀.pos k
  by_cases hpos : ∀ q ∈ clusterCone d B₀ w, 0 < q k
  · exact ⟨true, hpos⟩
  · by_cases hneg : ∀ q ∈ clusterCone d B₀ w, q k < 0
    · exact ⟨false, hneg⟩
    · exfalso
      push Not at hpos hneg
      obtain ⟨q₁, hq₁_c, hq₁_le⟩ := hpos
      obtain ⟨q₂, hq₂_c, hq₂_ge⟩ := hneg
      let C := (ySeedAtWord B₀ w).cMatrix
      let eK : I → ℚ := Pi.single k 1
      obtain ⟨δ₁, hδ₁, hbd₁⟩ := exists_small_pos_for_bounds (Finset.univ : Finset I)
        (fun i ↦ weightedDotQ d (ratRow C i) q₁) (fun i ↦ weightedDotQ d (ratRow C i) eK)
        (fun i _ ↦ hq₁_c i)
      let p₁ : I → ℚ := q₁ - δ₁ • eK
      have hp₁_c : p₁ ∈ clusterCone d B₀ w := fun i ↦ by
        have h1 := hbd₁ i (Finset.mem_univ i)
        have habs := abs_lt.mp (by rw [abs_mul, abs_of_pos hδ₁]; exact h1 :
          |δ₁ * weightedDotQ d (ratRow C i) eK| < weightedDotQ d (ratRow C i) q₁)
        have heq : weightedDotQ d (ratRow C i) p₁ =
            weightedDotQ d (ratRow C i) q₁ - δ₁ * weightedDotQ d (ratRow C i) eK := by
          simp only [p₁, sub_eq_add_neg, weightedDotQ_add_right, weightedDotQ_neg_right,
            weightedDotQ_smul_right]
        linarith
      have hp₁_k : p₁ k < 0 := by
        simp only [p₁, Pi.sub_apply, Pi.smul_apply, eK, Pi.single_eq_same, smul_eq_mul, mul_one]
        linarith
      obtain ⟨δ₂, hδ₂, hbd₂⟩ := exists_small_pos_for_bounds (Finset.univ : Finset I)
        (fun i ↦ weightedDotQ d (ratRow C i) q₂) (fun i ↦ weightedDotQ d (ratRow C i) eK)
        (fun i _ ↦ hq₂_c i)
      let p₂ : I → ℚ := q₂ + δ₂ • eK
      have hp₂_c : p₂ ∈ clusterCone d B₀ w := fun i ↦ by
        have h2 := hbd₂ i (Finset.mem_univ i)
        have habs := abs_lt.mp (by rw [abs_mul, abs_of_pos hδ₂]; exact h2 :
          |δ₂ * weightedDotQ d (ratRow C i) eK| < weightedDotQ d (ratRow C i) q₂)
        have heq : weightedDotQ d (ratRow C i) p₂ =
            weightedDotQ d (ratRow C i) q₂ + δ₂ * weightedDotQ d (ratRow C i) eK := by
          simp only [p₂, weightedDotQ_add_right, weightedDotQ_smul_right]
        linarith
      have hp₂_k : 0 < p₂ k := by
        simp only [p₂, Pi.add_apply, Pi.smul_apply, eK, Pi.single_eq_same, smul_eq_mul, mul_one]
        linarith
      let T : Finset (I → ℚ) := (primVecs I 1).image toRatVec
      have hT : ∀ t ∈ T, t ≠ 0 := fun t ht ↦ by
        rcases Finset.mem_image.mp ht with ⟨a, ha, rfl⟩
        exact toRatVec_ne_zero (primVecs_ne_zero a ha)
      let P₁ : Finset (I → ℚ) :=
        insert (-toRatVec (Pi.single k 1)) (Finset.univ.image (ratRow C))
      obtain ⟨r₁, hr₁P, hr₁T⟩ := exists_small_perturb hB₀.pos p₁ P₁ T
        (fun p hp ↦ by
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · rw [weightedDotQ_neg_left, weightedDotQ_toRatVec, dotQ_single]; nlinarith
          · rcases Finset.mem_image.mp hp' with ⟨i, _, rfl⟩; exact hp₁_c i) hT
      let P₂ : Finset (I → ℚ) :=
        insert (toRatVec (Pi.single k 1)) (Finset.univ.image (ratRow C))
      obtain ⟨r₂, hr₂P, hr₂T⟩ := exists_small_perturb hB₀.pos p₂ P₂ T
        (fun p hp ↦ by
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · rw [weightedDotQ_toRatVec, dotQ_single]; exact mul_pos hdk hp₂_k
          · rcases Finset.mem_image.mp hp' with ⟨i, _, rfl⟩; exact hp₂_c i) hT
      have hr₁_c : r₁ ∈ clusterCone d B₀ w := fun i ↦
        hr₁P _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
      have hr₂_c : r₂ ∈ clusterCone d B₀ w := fun i ↦
        hr₂P _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
      have hr₁_ne : ∀ a ∈ primVecs I 1, dotQ d a r₁ ≠ 0 := fun a ha ↦
        hr₁T _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
      have hr₂_ne : ∀ a ∈ primVecs I 1, dotQ d a r₂ ≠ 0 := fun a ha ↦
        hr₂T _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
      have hs₁ : (chamberOfPoint (primVecs I 1) d hr₁_ne).sign (Pi.single k 1) = false := by
        rw [chamberOfPoint_sign hr₁_ne (single_mem_primVecs le_rfl k)]
        have hlt := hr₁P (-toRatVec (Pi.single k 1)) (Finset.mem_insert_self _ _)
        rw [weightedDotQ_neg_left, weightedDotQ_toRatVec] at hlt
        simp [not_lt.mpr (by linarith : dotQ d (Pi.single k 1) r₁ ≤ 0)]
      have hs₂ : (chamberOfPoint (primVecs I 1) d hr₂_ne).sign (Pi.single k 1) = true := by
        rw [chamberOfPoint_sign hr₂_ne (single_mem_primVecs le_rfl k)]
        have hgt := hr₂P (toRatVec (Pi.single k 1)) (Finset.mem_insert_self _ _)
        rw [weightedDotQ_toRatVec] at hgt
        simp [hgt]
      exact diagram_eval_ne_of_ek_sign_ne (canonicalDiagram hB₀ hU 1) le_rfl k
        (by rw [hs₁, hs₂]; decide) (hconst hr₁_c hr₂_c hr₁_ne hr₂_ne)

/-- Pullback constancy wrapper in the negative `e_k`-half-space: if the canonical diagram for `B'`
agrees on the `mutDualPosQ`-images of points in `σ₁` and `σ₂`, then the canonical diagram for
`B₀ = squareMatrixMutation B' k` agrees on `σ₁` and `σ₂`. -/
public theorem canonicalDiagram_eval_eq_of_mut_neg_eq {I : Type*} [Fintype I] [DecidableEq I]
    {B' B₀ : Matrix I I ℤ} {d : I → ℤ} {k : I} (hBB : squareMatrixMutation B' k = B₀)
    (hB' : B'.IsSkewSymmetrizer d) (hU' : IsUnit B'.det)
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) {L : ℕ} (hL : 1 ≤ L)
    {σ₁ σ₂ : Chamber (primVecs I L) d}
    (hσ₁ : σ₁.sign (Pi.single k 1) = false) (hσ₂ : σ₂.sign (Pi.single k 1) = false)
    {q₁ q₂ : I → ℚ}
    (hq₁ : InChamber (primVecs I L) d σ₁ q₁) (hq₂ : InChamber (primVecs I L) d σ₂ q₂)
    (hq'₁ : ∀ a' ∈ primVecs I (mutScale B' k * L), dotQ d a' (mutDualPosQ B' k q₁) ≠ 0)
    (hq'₂ : ∀ a' ∈ primVecs I (mutScale B' k * L), dotQ d a' (mutDualPosQ B' k q₂) ≠ 0)
    (heq' : (canonicalDiagram hB' hU' (mutScale B' k * L)).eval
        (chamberOfPoint (primVecs I (mutScale B' k * L)) d hq'₁) =
      (canonicalDiagram hB' hU' (mutScale B' k * L)).eval
        (chamberOfPoint (primVecs I (mutScale B' k * L)) d hq'₂)) :
    (canonicalDiagram hB₀ hU L).eval σ₁ = (canonicalDiagram hB₀ hU L).eval σ₂ := by
  subst hBB
  rw [canonicalDiagram_mut_neg hB' hU' k hL hσ₁ hq₁ hq'₁,
    canonicalDiagram_mut_neg hB' hU' k hL hσ₂ hq₂ hq'₂]
  congr 2; exact Subtype.ext heq'

/-- Pullback constancy wrapper in the positive `e_k`-half-space: if the canonical diagram for `B'`
agrees on the `mutDualNegQ`-images of points in `σ₁` and `σ₂`, then the canonical diagram for
`B₀ = squareMatrixMutation B' k` agrees on `σ₁` and `σ₂`. -/
public theorem canonicalDiagram_eval_eq_of_mut_pos_eq {I : Type*} [Fintype I] [DecidableEq I]
    {B' B₀ : Matrix I I ℤ} {d : I → ℤ} {k : I} (hBB : squareMatrixMutation B' k = B₀)
    (hB' : B'.IsSkewSymmetrizer d) (hU' : IsUnit B'.det)
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) {L : ℕ} (hL : 1 ≤ L)
    {σ₁ σ₂ : Chamber (primVecs I L) d}
    (hσ₁ : σ₁.sign (Pi.single k 1) = true) (hσ₂ : σ₂.sign (Pi.single k 1) = true)
    {q₁ q₂ : I → ℚ}
    (hq₁ : InChamber (primVecs I L) d σ₁ q₁) (hq₂ : InChamber (primVecs I L) d σ₂ q₂)
    (hq'₁ : ∀ a' ∈ primVecs I (mutScale B' k * L), dotQ d a' (mutDualNegQ B' k q₁) ≠ 0)
    (hq'₂ : ∀ a' ∈ primVecs I (mutScale B' k * L), dotQ d a' (mutDualNegQ B' k q₂) ≠ 0)
    (heq' : (canonicalDiagram hB' hU' (mutScale B' k * L)).eval
        (chamberOfPoint (primVecs I (mutScale B' k * L)) d hq'₁) =
      (canonicalDiagram hB' hU' (mutScale B' k * L)).eval
        (chamberOfPoint (primVecs I (mutScale B' k * L)) d hq'₂)) :
    (canonicalDiagram hB₀ hU L).eval σ₁ = (canonicalDiagram hB₀ hU L).eval σ₂ := by
  subst hBB
  rw [canonicalDiagram_mut_pos hB' hU' k hL hσ₁ hq₁ hq'₁,
    canonicalDiagram_mut_pos hB' hU' k hL hσ₂ hq₂ hq'₂]
  congr 1; apply Subtype.ext; dsimp only; rw [heq']

/-- In the negative `e_k`-half-space, the logarithm of a wall crossing in
`canonicalDiagram hB₀ hU L` (where `B₀ = squareMatrixMutation B' k`) is the `mutLiePos`-image of
the corresponding pulled-back crossing logarithm in `canonicalDiagram hB' hU'`. -/
public theorem logMap_crossing_of_mut_neg {I : Type*} [Fintype I] [DecidableEq I]
    {B' B₀ : Matrix I I ℤ} {d : I → ℤ} {k : I} (hBB : squareMatrixMutation B' k = B₀)
    (hB' : B'.IsSkewSymmetrizer d) (hU' : IsUnit B'.det)
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) {L : ℕ} (hL : 1 ≤ L)
    {σ₁ σ₂ : Chamber (primVecs I L) d}
    (hσ₁ : σ₁.sign (Pi.single k 1) = false) (hσ₂ : σ₂.sign (Pi.single k 1) = false)
    {q₁ q₂ : I → ℚ}
    (hq₁ : InChamber (primVecs I L) d σ₁ q₁) (hq₂ : InChamber (primVecs I L) d σ₂ q₂)
    (hq'₁ : ∀ a' ∈ primVecs I (mutScale B' k * L), dotQ d a' (mutDualPosQ B' k q₁) ≠ 0)
    (hq'₂ : ∀ a' ∈ primVecs I (mutScale B' k * L), dotQ d a' (mutDualPosQ B' k q₂) ≠ 0) :
    logMap (((canonicalDiagram hB₀ hU L).eval σ₁)⁻¹ *
        (canonicalDiagram hB₀ hU L).eval σ₂) =
      mutLiePos B' k L (logMap
        (((canonicalDiagram hB' hU' (mutScale B' k * L)).eval
            (chamberOfPoint (primVecs I (mutScale B' k * L)) d hq'₁))⁻¹ *
          (canonicalDiagram hB' hU' (mutScale B' k * L)).eval
            (chamberOfPoint (primVecs I (mutScale B' k * L)) d hq'₂))) := by
  subst hBB
  rw [canonicalDiagram_mut_neg hB' hU' k hL hσ₁ hq₁ hq'₁,
    canonicalDiagram_mut_neg hB' hU' k hL hσ₂ hq₂ hq'₂]
  let g₁ : boundedPosSubgroup (L := mutScale B' k * L) hB' hU' k :=
    ⟨(canonicalDiagram hB' hU' (mutScale B' k * L)).eval
        (chamberOfPoint (primVecs I (mutScale B' k * L)) d hq'₁),
      canonicalDiagram_mem_boundedPos hB' hU' k (le_trans hL (le_mutScale_mul B' k L))
        (pullback_pos_sign_ek hL hσ₁ hq₁ hq'₁)⟩
  let g₂ : boundedPosSubgroup (L := mutScale B' k * L) hB' hU' k :=
    ⟨(canonicalDiagram hB' hU' (mutScale B' k * L)).eval
        (chamberOfPoint (primVecs I (mutScale B' k * L)) d hq'₂),
      canonicalDiagram_mem_boundedPos hB' hU' k (le_trans hL (le_mutScale_mul B' k L))
        (pullback_pos_sign_ek hL hσ₂ hq₂ hq'₂)⟩
  have hcancel : (initWallElem (hB'.squareMatrixMutation k)
        (isUnit_det_squareMatrixMutation hB' hU' k) L k * mutGroupPos hB' hU' k L g₁)⁻¹ *
      (initWallElem (hB'.squareMatrixMutation k)
        (isUnit_det_squareMatrixMutation hB' hU' k) L k * mutGroupPos hB' hU' k L g₂) =
      mutGroupPos hB' hU' k L (g₁⁻¹ * g₂) := by
    rw [map_mul, map_inv]; group
  change logMap ((initWallElem (hB'.squareMatrixMutation k)
        (isUnit_det_squareMatrixMutation hB' hU' k) L k * mutGroupPos hB' hU' k L g₁)⁻¹ *
      (initWallElem (hB'.squareMatrixMutation k)
        (isUnit_det_squareMatrixMutation hB' hU' k) L k * mutGroupPos hB' hU' k L g₂)) = _
  rw [hcancel, logMap_mutGroupPos]; rfl

/-- In the positive `e_k`-half-space, the logarithm of a wall crossing in
`canonicalDiagram hB₀ hU L` (where `B₀ = squareMatrixMutation B' k`) is the `mutLieNeg`-image of
the corresponding pulled-back crossing logarithm in `canonicalDiagram hB' hU'`. -/
public theorem logMap_crossing_of_mut_pos {I : Type*} [Fintype I] [DecidableEq I]
    {B' B₀ : Matrix I I ℤ} {d : I → ℤ} {k : I} (hBB : squareMatrixMutation B' k = B₀)
    (hB' : B'.IsSkewSymmetrizer d) (hU' : IsUnit B'.det)
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) {L : ℕ} (hL : 1 ≤ L)
    {σ₁ σ₂ : Chamber (primVecs I L) d}
    (hσ₁ : σ₁.sign (Pi.single k 1) = true) (hσ₂ : σ₂.sign (Pi.single k 1) = true)
    {q₁ q₂ : I → ℚ}
    (hq₁ : InChamber (primVecs I L) d σ₁ q₁) (hq₂ : InChamber (primVecs I L) d σ₂ q₂)
    (hq'₁ : ∀ a' ∈ primVecs I (mutScale B' k * L), dotQ d a' (mutDualNegQ B' k q₁) ≠ 0)
    (hq'₂ : ∀ a' ∈ primVecs I (mutScale B' k * L), dotQ d a' (mutDualNegQ B' k q₂) ≠ 0) :
    logMap (((canonicalDiagram hB₀ hU L).eval σ₁)⁻¹ *
        (canonicalDiagram hB₀ hU L).eval σ₂) =
      mutLieNeg B' k L (logMap
        (((canonicalDiagram hB' hU' (mutScale B' k * L)).eval
            (chamberOfPoint (primVecs I (mutScale B' k * L)) d hq'₁))⁻¹ *
          (canonicalDiagram hB' hU' (mutScale B' k * L)).eval
            (chamberOfPoint (primVecs I (mutScale B' k * L)) d hq'₂))) := by
  subst hBB
  rw [canonicalDiagram_mut_pos hB' hU' k hL hσ₁ hq₁ hq'₁,
    canonicalDiagram_mut_pos hB' hU' k hL hσ₂ hq₂ hq'₂]
  let g₁ : boundedNegSubgroup (L := mutScale B' k * L) hB' hU' k :=
    ⟨(initWallElem hB' hU' (mutScale B' k * L) k)⁻¹ *
        (canonicalDiagram hB' hU' (mutScale B' k * L)).eval
          (chamberOfPoint (primVecs I (mutScale B' k * L)) d hq'₁),
      canonicalDiagram_mem_boundedNeg hB' hU' k (le_trans hL (le_mutScale_mul B' k L))
        (pullback_neg_sign_ek hL hσ₁ hq₁ hq'₁)⟩
  let g₂ : boundedNegSubgroup (L := mutScale B' k * L) hB' hU' k :=
    ⟨(initWallElem hB' hU' (mutScale B' k * L) k)⁻¹ *
        (canonicalDiagram hB' hU' (mutScale B' k * L)).eval
          (chamberOfPoint (primVecs I (mutScale B' k * L)) d hq'₂),
      canonicalDiagram_mem_boundedNeg hB' hU' k (le_trans hL (le_mutScale_mul B' k L))
        (pullback_neg_sign_ek hL hσ₂ hq₂ hq'₂)⟩
  have hcancel : (mutGroupNeg hB' hU' k L g₁)⁻¹ * mutGroupNeg hB' hU' k L g₂ =
      mutGroupNeg hB' hU' k L (g₁⁻¹ * g₂) := by
    rw [map_mul, map_inv]
  change logMap ((mutGroupNeg hB' hU' k L g₁)⁻¹ * mutGroupNeg hB' hU' k L g₂) = _
  rw [hcancel, logMap_mutGroupNeg]
  congr 2
  change ((initWallElem hB' hU' (mutScale B' k * L) k)⁻¹ * _)⁻¹ *
      ((initWallElem hB' hU' (mutScale B' k * L) k)⁻¹ * _) = _
  group

/-- Across an initial coordinate wall `Pi.single j 1`, the crossing logarithm of
`canonicalDiagram hB₀ hU L` has nonzero `Pi.single j 1`-coefficient. -/
public theorem logMap_initWall_coeff_single_ne_zero {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) {L : ℕ} (hL : 1 ≤ L) (j : I)
    {σ₁ σ₂ : Chamber (primVecs I L) d}
    (hadj : Adjacent (primVecs I L) d (Pi.single j 1) σ₁ σ₂) :
    (logMap (((canonicalDiagram hB₀ hU L).eval σ₁)⁻¹ *
      (canonicalDiagram hB₀ hU L).eval σ₂)).coeff (Pi.single j 1) ≠ 0 := by
  rw [diagram_initWall_eq (canonicalDiagram hB₀ hU L) hL j hadj,
    logMap_initWallElem, initWallLie_coeff]
  have hcond : (Pi.single j 1 : I → ℕ) =
        (Pi.single j 1 : I → ℕ) j • (Pi.single j 1 : I → ℕ) ∧
      1 ≤ (Pi.single j 1 : I → ℕ) j ∧ (Pi.single j 1 : I → ℕ) j ≤ L := by
    simp [hL]
  split_ifs
  simp only [Pi.single_eq_same, Nat.sub_self, pow_zero, Nat.cast_one, one_pow, div_one, mul_one]
  exact inv_ne_zero (by exact_mod_cast (hB₀.pos j).ne')

/-! ### 3. Piecewise-Linear Transformation of $c$-Vectors Along `k :: u` -/

public section

/-- Piecewise-linear primal mutation map selected by sign flag `ε : Bool`. -/
def mutPrimalByBool {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) (ε : Bool) : (I → ℤ) → (I → ℤ) :=
  if ε then mutPrimalNeg B₀ k else mutPrimalPos B₀ k

/-- Evaluating `mutPrimalByBool B₀ k true` yields `mutPrimalNeg B₀ k`. -/
@[simp] theorem mutPrimalByBool_true {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) (n : I → ℤ) :
    mutPrimalByBool B₀ k true n = mutPrimalNeg B₀ k n := by rfl

/-- Evaluating `mutPrimalByBool B₀ k false` yields `mutPrimalPos B₀ k`. -/
@[simp] theorem mutPrimalByBool_false {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) (n : I → ℤ) :
    mutPrimalByBool B₀ k false n = mutPrimalPos B₀ k n := by rfl

/-- Additivity of `mutPrimalByBool B₀ k ε`. -/
theorem mutPrimalByBool_add {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) (ε : Bool) (n₁ n₂ : I → ℤ) :
    mutPrimalByBool B₀ k ε (n₁ + n₂) =
      mutPrimalByBool B₀ k ε n₁ + mutPrimalByBool B₀ k ε n₂ := by
  cases ε <;> simp

/-- Integer scalar homogeneity of `mutPrimalByBool B₀ k ε`. -/
theorem mutPrimalByBool_smul {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) (ε : Bool) (c : ℤ) (n : I → ℤ) :
    mutPrimalByBool B₀ k ε (c • n) = c • mutPrimalByBool B₀ k ε n := by
  cases ε
  · exact mutPrimalPos_smul B₀ k c n
  · exact mutPrimalNeg_smul B₀ k c n

/-- Negation compatibility of `mutPrimalByBool B₀ k ε`. -/
theorem mutPrimalByBool_neg {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) (ε : Bool) (n : I → ℤ) :
    mutPrimalByBool B₀ k ε (-n) = -mutPrimalByBool B₀ k ε n := by
  simpa using mutPrimalByBool_smul B₀ k ε (-1) n

/-- Outside coordinate `k`, `mutPrimalByBool B₀ k ε` acts as the identity. -/
theorem mutPrimalByBool_apply_ne {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) (ε : Bool) (n : I → ℤ) {i : I} (hi : i ≠ k) :
    mutPrimalByBool B₀ k ε n i = n i := by
  cases ε <;> simp [hi]

/-- When `B₀ k k = 0`, `mutPrimalByBool B₀ k ε` negates the `k`-th standard basis vector. -/
theorem mutPrimalByBool_single_self {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {k : I} (hkk : B₀ k k = 0) (ε : Bool) :
    mutPrimalByBool B₀ k ε (Pi.single k 1) = -Pi.single k 1 := by
  ext i
  cases ε <;> by_cases hi : i = k
  · subst hi
    simp [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', hkk]
  · simp [hi]
  · subst hi
    simp [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', hkk]
  · simp [hi]

end

/-- Piecewise-linear transformation law for $c$-vectors under prepending `k` to a mutation word
`u`: assuming sign coherence on shorter words and constant strict sign `ε` of the `k`-th
coordinate on the mutated cluster cones up to length `u.length`, each $c$-vector along `k :: u`
is the `mutPrimalByBool B₀ k ε`-image of the corresponding $c$-vector along `u` for
`squareMatrixMutation B₀ k`. -/
public theorem cMatrix_cons_eq_mutPrimal {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (k : I) :
    ∀ u : List I,
      (∀ v : List I, v.length < u.length →
        (ySeedAtWord (squareMatrixMutation B₀ k) v).IsSignCoherent ∧
        (ySeedAtWord B₀ (k :: v)).IsSignCoherent) →
      (∀ v : List I, v.length ≤ u.length →
        ∃ ε : Bool, ∀ q' ∈ clusterCone d (squareMatrixMutation B₀ k) v,
          if ε then 0 < q' k else q' k < 0) →
      ∀ (ε : Bool),
        (∀ q' ∈ clusterCone d (squareMatrixMutation B₀ k) u,
          if ε then 0 < q' k else q' k < 0) →
        ∀ i : I, (ySeedAtWord B₀ (k :: u)).cMatrix i =
          mutPrimalByBool B₀ k ε ((ySeedAtWord (squareMatrixMutation B₀ k) u).cMatrix i) := by
  set B' := squareMatrixMutation B₀ k
  have hB' : B'.IsSkewSymmetrizer d := hB₀.squareMatrixMutation k
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro _ _ ε hε i
    have hε_true : ε = true := by
      have h1 : (fun _ : I ↦ (1 : ℚ)) ∈ clusterCone d B' [] := fun r ↦ by
        rw [ySeedAtWord_nil, weightedDotQ_def]
        have hsum : ∑ j : I, (d j : ℚ) * (ratRow (initialYSeed B').cMatrix r j) * 1 =
            (d r : ℚ) := by
          simp [ratRow_apply, initialYSeed_cMatrix, Matrix.one_apply]
        rw [hsum]; exact_mod_cast hB₀.pos r
      have h := hε _ h1
      cases ε
      · norm_num at h
      · rfl
    subst hε_true
    ext j
    simp only [ySeedAtWord_singleton, TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply,
      initialYSeed_cMatrix, initialYSeed_exchange, Matrix.one_apply, ySeedAtWord_nil,
      mutPrimalByBool_true, mutPrimalNeg_apply]
    have hcs : cVectorSign (fun j : I ↦ if k = j then (1 : ℤ) else 0) = 1 := by
      rw [cVectorSign_eq_one_iff]; exact ⟨k, by simp⟩
    have hrow : (1 : Matrix I I ℤ) k = fun j ↦ if k = j then 1 else 0 := by
      ext m; simp [Matrix.one_apply]
    by_cases hi : i = k <;> by_cases hj : j = k
    · subst hi; subst hj
      simp [mul_ite, mul_zero, hB₀.apply_self j]
    · subst hi; simp [hj, Ne.symm hj]
    · subst hj
      rw [hrow, hcs, one_mul]
      simp [hi, mul_ite, mul_zero]
    · rw [hrow, hcs, one_mul]
      simp [hi, hj, Ne.symm hj]
  | append_singleton u₀ j ih =>
    intro hsc hcone_all ε hε
    have hlen : u₀.length < (u₀ ++ [j]).length := by simp
    obtain ⟨ε₀, hε₀⟩ := hcone_all u₀ hlen.le
    have hprev := ih
      (fun v hv ↦ hsc v (lt_trans hv hlen))
      (fun v hv ↦ hcone_all v (le_trans hv hlen.le))
      ε₀ hε₀
    set C'₀ := (ySeedAtWord B' u₀).cMatrix
    set C₀ := (ySeedAtWord B₀ (k :: u₀)).cMatrix
    set Bu := matrixAtWord B' u₀
    have hEx' : (ySeedAtWord B' u₀).exchange = Bu := ySeedAtWord_exchange B' u₀
    have hEx : (ySeedAtWord B₀ (k :: u₀)).exchange = Bu := by
      rw [ySeedAtWord_exchange, matrixAtWord_cons]
    have hstep' : (ySeedAtWord B' (u₀ ++ [j])).cMatrix = cMatrixMutation C'₀ Bu j := by
      rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, hEx']
    have hstep : (ySeedAtWord B₀ (k :: (u₀ ++ [j]))).cMatrix = cMatrixMutation C₀ Bu j := by
      have hcons : k :: (u₀ ++ [j]) = (k :: u₀) ++ [j] := rfl
      rw [hcons, ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, hEx]
    by_cases hpm : C'₀ j = Pi.single k 1 ∨ C'₀ j = -Pi.single k 1
    · let s : ℤ := if ε₀ then 1 else -1
      have hCj' : C'₀ j = s • (Pi.single k 1 : I → ℤ) := by
        obtain ⟨q'₀, hq'₀⟩ := clusterCone_nonempty hB₀.pos B' u₀
        have hq'k := hε₀ q'₀ hq'₀
        have hposj := hq'₀ j
        have hdk : (0 : ℚ) < (d k : ℚ) := by exact_mod_cast hB₀.pos k
        rcases hpm with h1 | h2
        · have hposk : 0 < q'₀ k := by
            have hdot : weightedDotQ d (ratRow C'₀ j) q'₀ = (d k : ℚ) * q'₀ k := by
              rw [weightedDotQ_def]
              simp [ratRow_apply, h1, Pi.single_apply]
            nlinarith
          have hε₀t : ε₀ = true := by cases ε₀ <;> simp at hq'k <;> [linarith; rfl]
          simp [s, hε₀t, h1]
        · have hnegk : q'₀ k < 0 := by
            have hdot : weightedDotQ d (ratRow C'₀ j) q'₀ = -((d k : ℚ) * q'₀ k) := by
              rw [weightedDotQ_def]
              simp [ratRow_apply, h2, Pi.single_apply]
            nlinarith
          have hε₀f : ε₀ = false := by cases ε₀ <;> simp at hq'k <;> [rfl; linarith]
          simp [s, hε₀f, h2]
      have hε_eq : ε = !ε₀ := by
        obtain ⟨q'₁, hq'₁⟩ := clusterCone_nonempty hB₀.pos B' (u₀ ++ [j])
        have hq'k := hε q'₁ hq'₁
        have hposj := hq'₁ j
        have hdk : (0 : ℚ) < (d k : ℚ) := by exact_mod_cast hB₀.pos k
        have hrowj : (ySeedAtWord B' (u₀ ++ [j])).cMatrix j =
            (-s) • (Pi.single k 1 : I → ℤ) := by
          rw [hstep', cMatrixMutation_apply_same, hCj']; ext m; simp
        have hdot : weightedDotQ d (ratRow (ySeedAtWord B' (u₀ ++ [j])).cMatrix j) q'₁ =
            -(s : ℚ) * ((d k : ℚ) * q'₁ k) := by
          rw [weightedDotQ_def]
          simp only [ratRow_apply, hrowj, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
            mul_one, mul_zero, Int.cast_ite, Int.cast_neg, Int.cast_zero, ite_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        cases ε₀ <;> cases ε <;>
          simp only [s, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one,
            neg_neg, one_mul, neg_mul] at hq'k hdot <;>
          first | rfl | nlinarith
      subst hε_eq
      have hCj : C₀ j = (-s) • (Pi.single k 1 : I → ℤ) := by
        rw [hprev j, hCj', mutPrimalByBool_smul, mutPrimalByBool_single_self (hB₀.apply_self k)]
        ext m; simp
      have hsign' : cVectorSign (C'₀ j) = s := by
        rw [hCj']; cases ε₀
        · simp only [s, Bool.false_eq_true, ↓reduceIte]
          rw [cVectorSign_eq_neg_one_iff]; intro m; by_cases hmk : m = k <;> simp [hmk]
        · simp only [s, ↓reduceIte]
          rw [cVectorSign_eq_one_iff]; exact ⟨k, by simp⟩
      have hsign : cVectorSign (C₀ j) = -s := by
        rw [hCj]; cases ε₀
        · simp only [s, Bool.false_eq_true, ↓reduceIte, neg_neg]
          rw [cVectorSign_eq_one_iff]; exact ⟨k, by simp⟩
        · simp only [s, ↓reduceIte]
          rw [cVectorSign_eq_neg_one_iff]; intro m; by_cases hmk : m = k <;> simp [hmk]
      have hdj_eq : d j = d k := cVector_symmetrizer_eq hB' u₀ hpm
      intro i
      rw [hstep, hstep']
      by_cases hij : i = j
      · subst hij
        rw [cMatrixMutation_apply_same, cMatrixMutation_apply_same, hCj, hCj',
          mutPrimalByBool_neg, mutPrimalByBool_smul,
          mutPrimalByBool_single_self (hB₀.apply_self k)]
        ext m; simp
      · have hsBu : s * Bu j i = -∑ b : I, B₀ k b * C'₀ i b := by
          have hskew := scSkewForm_cMatrix hB' u₀ j i
          have hlhs : scSkewForm B' d (C'₀ j) (C'₀ i) =
              s * d k * ∑ b : I, (-B₀ k b) * C'₀ i b := by
            rw [scSkewForm_def]
            have hsum1 : ∑ a : I, ∑ b : I, C'₀ j a * (d a * B' a b) * C'₀ i b =
                ∑ b : I, s * (d k * B' k b) * C'₀ i b := by
              rw [Finset.sum_eq_single k]
              · simp [hCj']
              · intro a _ hak; simp [hCj', hak]
              · intro hk; exact absurd (Finset.mem_univ k) hk
            rw [hsum1, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            simp only [B', squareMatrixMutation_apply_row]; ring
          have hdk_ne : d k ≠ 0 := (hB₀.pos k).ne'
          have heq1 : d k * Bu j i = d k * (s * ∑ b : I, (-B₀ k b) * C'₀ i b) := by
            have : d j * Bu j i = s * d k * ∑ b : I, (-B₀ k b) * C'₀ i b := by
              rw [← hskew, hlhs]
            rw [hdj_eq] at this; linarith
          have hBu : Bu j i = s * ∑ b : I, (-B₀ k b) * C'₀ i b :=
            mul_left_cancel₀ hdk_ne heq1
          have hss : s * s = 1 := by cases ε₀ <;> simp [s]
          calc s * Bu j i = (s * s) * ∑ b : I, (-B₀ k b) * C'₀ i b := by rw [hBu]; ring
            _ = -∑ b : I, B₀ k b * C'₀ i b := by
              rw [hss, one_mul, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun b _ ↦ by ring
        ext m
        rw [cMatrixMutation_apply_of_ne hij, hsign, hprev i, hCj]
        have hstep'_vec : cMatrixMutation C'₀ Bu j i =
            C'₀ i + (s * Bu j i)⁺ • (s • (Pi.single k 1 : I → ℤ)) := by
          ext r; rw [cMatrixMutation_apply_of_ne hij, hsign', hCj']; simp
        rw [hstep'_vec, mutPrimalByBool_add, mutPrimalByBool_smul, mutPrimalByBool_smul,
          mutPrimalByBool_single_self (hB₀.apply_self k)]
        by_cases hmk : m = k
        · subst m
          simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_eq_same, smul_eq_mul,
            mul_one]
          have hdiff : mutPrimalByBool B₀ k ε₀ (C'₀ i) k -
              mutPrimalByBool B₀ k (!ε₀) (C'₀ i) k =
              s * ∑ b : I, B₀ k b * C'₀ i b := by
            cases ε₀
            · simp only [s, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                mutPrimalByBool_false, mutPrimalByBool_true, mutPrimalPos_apply,
                mutPrimalNeg_apply]
              have hsub : (∑ b : I, (B₀ k b)⁻ * C'₀ i b) -
                  (∑ b : I, (B₀ k b)⁺ * C'₀ i b) =
                  -(∑ b : I, B₀ k b * C'₀ i b) := by
                rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                rw [← sub_mul, ← neg_mul, ← neg_sub, posPart_sub_negPart]
              linarith
            · simp only [s, ↓reduceIte, Bool.not_true, mutPrimalByBool_true,
                mutPrimalByBool_false, mutPrimalPos_apply, mutPrimalNeg_apply, one_mul]
              have hsub : (∑ b : I, (B₀ k b)⁺ * C'₀ i b) -
                  (∑ b : I, (B₀ k b)⁻ * C'₀ i b) =
                  ∑ b : I, B₀ k b * C'₀ i b := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                rw [← sub_mul, posPart_sub_negPart]
              linarith
          have hpos_diff : (-s * Bu j i)⁺ - (s * Bu j i)⁺ = -(s * Bu j i) := by
            have : (-s * Bu j i)⁺ = (-(s * Bu j i))⁺ := by ring_nf
            rw [this, posPart_neg]
            linarith [posPart_sub_negPart (s * Bu j i)]
          have hprod : ((-s * Bu j i)⁺ - (s * Bu j i)⁺) * s =
              s * ∑ b : I, B₀ k b * C'₀ i b := by
            rw [hpos_diff, hsBu]; ring
          linarith
        · simp [mutPrimalByBool_apply_ne B₀ k _ _ hmk, hmk]
    · push Not at hpm
      have hsc' : IsSignCoherentVec (C'₀ j) := (hsc u₀ hlen).1 j
      have hsc0 : IsSignCoherentVec (C₀ j) := (hsc u₀ hlen).2 j
      have ha'_ne : absVec (C'₀ j) ≠ Pi.single k 1 := fun h ↦ by
        rcases (absVec_eq_single_iff hsc').mp h with h1 | h2
        · exact hpm.1 h1
        · exact hpm.2 h2
      obtain ⟨r, hrk, har⟩ := exists_ne_coord_pos_of_isPrimVec_ne_single
        (isPrimVec_absVec_cMatrix B' u₀ j) ha'_ne
      have hCr_ne : C'₀ j r ≠ 0 := by
        intro h0
        have h' : 0 < (C'₀ j r).natAbs := har
        simp [h0] at h'
      have hCr_eq : C₀ j r = C'₀ j r := by
        rw [hprev j, mutPrimalByBool_apply_ne B₀ k ε₀ _ hrk]
      have hsign_eq : cVectorSign (C₀ j) = cVectorSign (C'₀ j) := by
        rcases lt_or_gt_of_ne hCr_ne with hlt | hgt
        · have hle' : ∀ m, C'₀ j m ≤ 0 := by
            rcases isSignCoherentVec_iff.mp hsc' with hp | hn
            · exact absurd (hp r) (not_le.mpr hlt)
            · exact hn
          have hle0 : ∀ m, C₀ j m ≤ 0 := by
            rcases isSignCoherentVec_iff.mp hsc0 with hp | hn
            · exact absurd (hCr_eq ▸ hp r) (not_le.mpr hlt)
            · exact hn
          rw [cVectorSign_eq_neg_one_iff.mpr hle0, cVectorSign_eq_neg_one_iff.mpr hle']
        · rw [cVectorSign_eq_one_iff.mpr ⟨r, hCr_eq ▸ hgt⟩,
            cVectorSign_eq_one_iff.mpr ⟨r, hgt⟩]
      have hε_eq : ε = ε₀ := by
        obtain ⟨q'₀, hq'₀⟩ := clusterFacet_nonempty hB₀.pos B' u₀ j
        have hq'₀_k := facet_ek_sign_of_cone_ek_sign hB₀.pos B' u₀ hε₀ hpm.1 hpm.2 hq'₀
        let ej : I → ℚ := dualOfCoord d B' u₀ (Pi.single j 1)
        let C'₁ := (ySeedAtWord B' (u₀ ++ [j])).cMatrix
        let P : Finset (I → ℚ) :=
          insert (if ε₀ then toRatVec (Pi.single k 1) else -toRatVec (Pi.single k 1))
            ((Finset.univ.erase j).image (ratRow C'₁))
        have hP_pos : ∀ p ∈ P, 0 < weightedDotQ d p q'₀ := fun p hp ↦ by
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · have hdk : (0 : ℚ) < (d k : ℚ) := by exact_mod_cast hB₀.pos k
            cases ε₀
            · simp only [Bool.false_eq_true, ↓reduceIte] at hq'₀_k ⊢
              rw [weightedDotQ_neg_left, weightedDotQ_toRatVec, dotQ_single]; nlinarith
            · simp only [↓reduceIte] at hq'₀_k ⊢
              rw [weightedDotQ_toRatVec, dotQ_single]; exact mul_pos hdk hq'₀_k
          · rcases Finset.mem_image.mp hp' with ⟨i, hi, rfl⟩
            have hij : i ≠ j := (Finset.mem_erase.mp hi).1
            have hrow : ratRow C'₁ i = ratRow C'₀ i +
                (((cVectorSign (C'₀ j) * Bu j i)⁺ : ℤ) : ℚ) • ratRow C'₀ j := by
              ext m; simp [C'₁, hstep', ratRow_apply, hij]
            rw [hrow, weightedDotQ_add_left, weightedDotQ_smul_left, hq'₀.1, mul_zero, add_zero]
            exact hq'₀.2 i hij
        obtain ⟨δ, hδ, hbd⟩ := exists_small_pos_for_bounds P
          (fun p ↦ weightedDotQ d p q'₀) (fun p ↦ weightedDotQ d p ej) hP_pos
        let q'₁ : I → ℚ := q'₀ - δ • ej
        have hP_q'₁ : ∀ p ∈ P, 0 < weightedDotQ d p q'₁ := fun p hp ↦ by
          have h1 := hbd p hp
          have habs := abs_lt.mp (by rw [abs_mul, abs_of_pos hδ]; exact h1 :
            |δ * weightedDotQ d p ej| < weightedDotQ d p q'₀)
          have hsub : weightedDotQ d p q'₁ =
              weightedDotQ d p q'₀ - δ * weightedDotQ d p ej := by
            simp only [q'₁, sub_eq_add_neg, weightedDotQ_add_right, weightedDotQ_neg_right,
              weightedDotQ_smul_right]
          linarith
        have hq'₁_in : q'₁ ∈ clusterCone d B' (u₀ ++ [j]) := fun i ↦ by
          by_cases hij : i = j
          · subst hij
            have hrow : ratRow (ySeedAtWord B' (u₀ ++ [i])).cMatrix i = -ratRow C'₀ i := by
              ext m; rw [ratRow_apply, hstep', cMatrixMutation_apply_same]; simp [ratRow_apply]
            rw [hrow, weightedDotQ_neg_left]
            have hsub : weightedDotQ d (ratRow C'₀ i) q'₁ =
                weightedDotQ d (ratRow C'₀ i) q'₀ -
                  δ * weightedDotQ d (ratRow C'₀ i) ej := by
              simp only [q'₁, sub_eq_add_neg, weightedDotQ_add_right, weightedDotQ_neg_right,
                weightedDotQ_smul_right]
            rw [hsub, hq'₀.1, weightedDotQ_dualOfCoord hB₀.pos B' u₀]; simp [hδ]
          · exact hP_q'₁ _ (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr
                ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩, rfl⟩))
        have hq'₁_k := hε q'₁ hq'₁_in
        have hq'₁_ek := hP_q'₁ _ (Finset.mem_insert_self _ _)
        have hdk : (0 : ℚ) < (d k : ℚ) := by exact_mod_cast hB₀.pos k
        cases ε <;> cases ε₀ <;>
          simp only [Bool.false_eq_true, ↓reduceIte, weightedDotQ_neg_left,
            weightedDotQ_toRatVec, dotQ_single] at hq'₁_k hq'₁_ek <;>
          first | rfl | nlinarith
      subst hε_eq
      intro i
      rw [hstep, hstep']
      by_cases hij : i = j
      · subst hij
        rw [cMatrixMutation_apply_same, cMatrixMutation_apply_same, hprev i, mutPrimalByBool_neg]
      · have hvec' : cMatrixMutation C'₀ Bu j i =
            C'₀ i + (cVectorSign (C'₀ j) * Bu j i)⁺ • C'₀ j := by
          ext m; simp [hij]
        have hvec : cMatrixMutation C₀ Bu j i =
            C₀ i + (cVectorSign (C'₀ j) * Bu j i)⁺ • C₀ j := by
          ext m; simp [hij, hsign_eq]
        rw [hvec, hvec', hprev i, hprev j, mutPrimalByBool_add, mutPrimalByBool_smul]

end ClusterConeSection

end TauCeti
