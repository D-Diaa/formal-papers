module

public import PaperLib.Algebra.KTheory.RelativeSpecial.Basic
public import PaperLib.LinearAlgebra.GeneralLinearGroup.GeneralElementary
public import PaperLib.RingTheory.UnimodularRow.KrullStableRank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Submodule
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FieldCardTwo

/-!
# Homology Stability for General Linear Groups over Dedekind Rings

For a commutative Dedekind ring $R$ or arithmetic $S$-integer localization
$R = \mathcal{O}_F[1/\ell]$ of Krull dimension at most $1$, Bass's Krull dimension bound gives
$\mathrm{sr}(R) \le 2$. Following Bass (1964), Vaserstein (1969), Maazen (1979), and van der Kallen
(1980) (see also Rosenberg (1994), *Algebraic K-Theory and Its Applications*, Chapters 4--5),
block-diagonal stabilization $\iota_{n, n+1} \colon \mathrm{GL}_n(R) \hookrightarrow
\mathrm{GL}_{n+1}(R)$ induces group-homology surjections for $n \ge 2m$ and isomorphisms for
$n \ge 2m + 1$, reducing stable Chern and Hurewicz receivers out of $H_m(\mathrm{GL}(R), A)$ to
finite-rank $\mathrm{GL}_{2m+1}(R)$.

## Main declarations

* `PaperLib.Algebra.KTheory.HomologyStability.ringKrullDim_le_of_isLocalization`,
  `PaperLib.Algebra.KTheory.HomologyStability.krullDimLE_of_isLocalization`
  (`krullDimLE_of_isLocalization`),
  `hasStableRange_two_of_krullDimLE_one`, `hasStableRange_two_of_isDedekindRing`,
  `bassStableRank_le_two_of_isDedekindRing`, `hasStableRange_two_of_isDedekindDomain`,
  `bassStableRank_localizationAway_le_two`,
  `PaperLib.Algebra.KTheory.HomologyStability.isGE2Ring_of_isLocalization_euclideanDomain`.
* `Algebra.KTheory.HomologyStability.affineParabolicSubgroup`,
  `Algebra.KTheory.HomologyStability.exists_elementary_vecMul_eq_lastBasisVec`,
  `Algebra.KTheory.HomologyStability.exists_glStabilize_mul_elementary_of_hasStableRange_two`.
* `Algebra.KTheory.HomologyStability.glHomologyStabilize`,
  `Algebra.KTheory.HomologyStability.isIso_glHomologyStabilize_zero`,
  `Algebra.KTheory.HomologyStability.glHomologyStabilize_one_surjective_of_hasStableRange_two`,
  `Algebra.KTheory.HomologyStability.isIso_glHomologyStabilize_one_of_three_le`.
* `Algebra.KTheory.HomologyStability.StableHomologyHom`,
  `Algebra.KTheory.HomologyStability.StableHomologyHom.equivDedekindBoundHom`,
  `Algebra.KTheory.HomologyStability.stableReceiverEquivDedekindBoundHom`.
* `Algebra.KTheory.HomologyStability.abelianizationGLTwoZModTwoEquiv`,
  `Algebra.KTheory.HomologyStability.not_surjective_glHomologyStabilize_one_one_zmod_two`,
  `Algebra.KTheory.HomologyStability.not_injective_glHomologyStabilize_one_two_int`.

## References

* H. Bass, *K-theory and stable algebra*, Publ. Math. IHES 22 (1964), 5--60.
* L. N. Vaserstein, *On the stabilization of the general linear group over a ring*, Mat. Sb. 79
  (1969), 405--424.
* H. Maazen, *Homology stability for the general linear group*, Utrecht thesis (1979).
* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269--295.
* J. Rosenberg, *Algebraic K-Theory and Its Applications*, GTM 147, Springer (1994), Chapters 4--5.
-/

public section
universe u
open CategoryTheory Matrix TensorProduct
open scoped commutatorElement nonZeroDivisors TensorProduct

namespace PaperLib.Algebra.KTheory.HomologyStability

/-! ## 1. Krull dimension, Dedekind localizations, and elementary unimodular orbits -/

/-- Localization of a commutative ring at `M` satisfies `ringKrullDim S ≤ ringKrullDim R`. -/
theorem ringKrullDim_le_of_isLocalization {R : Type*} [CommRing R] (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] :
    ringKrullDim S ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono
    (fun P : PrimeSpectrum S ↦ ⟨Ideal.comap (algebraMap R S) P.asIdeal, P.isPrime.comap _⟩)
    fun _ _ hPQ ↦ (IsLocalization.orderEmbedding M S).lt_iff_lt.mpr hPQ
/-- Localization preserves Krull dimension bounds `Ring.KrullDimLE d`. -/
theorem krullDimLE_of_isLocalization {R : Type*} [CommRing R] {d : ℕ} [Ring.KrullDimLE d R]
    (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] :
    Ring.KrullDimLE d S :=
  Ring.krullDimLE_iff.mpr ((ringKrullDim_le_of_isLocalization M S).trans
    (Ring.krullDimLE_iff.mp ‹_›))
/-- Localizing a Dedekind domain `R` away from `ℓ ≠ 0` yields a Dedekind domain. -/
theorem isDedekindDomain_localizationAway {R : Type*} [CommRing R] [IsDedekindDomain R] {ℓ : R}
    (hℓ : ℓ ≠ 0) : IsDedekindDomain (Localization.Away ℓ) := by
  have hle : Submonoid.powers ℓ ≤ R⁰ := by
    rintro _ ⟨k, rfl⟩
    exact pow_mem (mem_nonZeroDivisors_of_ne_zero hℓ) k
  have hdom : IsDomain (Localization.Away ℓ) := IsLocalization.isDomain_localization hle
  exact IsLocalization.isDedekindDomain R hle (Localization.Away ℓ)
/-- Commutative Noetherian rings of Krull dimension `≤ 1` satisfy `Ring.HasStableRange 2`. -/
theorem hasStableRange_two_of_krullDimLE_one (R : Type*) [CommRing R] [IsNoetherianRing R]
    [Ring.KrullDimLE 1 R] : Ring.HasStableRange 2 R :=
  Ring.hasStableRange_succ_of_ringKrullDim_le R 1
    (by simpa using (Ring.krullDimLE_iff (n := 1) (R := R)).mp ‹_›)
/-- Every Dedekind ring `R` satisfies `Ring.HasStableRange 2 R`. -/
theorem hasStableRange_two_of_isDedekindRing (R : Type*) [CommRing R] [IsDedekindRing R] :
    Ring.HasStableRange 2 R := hasStableRange_two_of_krullDimLE_one R
/-- Every Dedekind ring `R` satisfies `Ring.bassStableRank R ≤ 2`. -/
theorem bassStableRank_le_two_of_isDedekindRing (R : Type*) [CommRing R] [IsDedekindRing R] :
    Ring.bassStableRank R ≤ 2 :=
  Ring.bassStableRank_le_two_iff.mpr (hasStableRange_two_of_isDedekindRing R)
/-- Every Dedekind domain `R` satisfies `Ring.HasStableRange 2 R`. -/
theorem hasStableRange_two_of_isDedekindDomain (R : Type*) [CommRing R] [IsDedekindDomain R] :
    Ring.HasStableRange 2 R :=
  Ring.hasStableRange_succ_of_ringKrullDim_le R 1
    (by simpa using (Ring.krullDimLE_iff (n := 1) (R := R)).mp inferInstance)
/-- Any localization `S` of a Dedekind ring `R` satisfies `Ring.HasStableRange 2 S`. -/
theorem hasStableRange_two_of_isLocalization_isDedekindRing {R : Type*} [CommRing R]
    [IsDedekindRing R] (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization M S] : Ring.HasStableRange 2 S := by
  have hnoeth : IsNoetherianRing S := IsLocalization.isNoetherianRing M S inferInstance
  have hdim : Ring.KrullDimLE 1 S := krullDimLE_of_isLocalization M S
  exact hasStableRange_two_of_krullDimLE_one S
/-- For every Dedekind ring `R` and `ℓ : R`, `Ring.HasStableRange 2 (Localization.Away ℓ)` holds. -/
theorem hasStableRange_two_localizationAway {R : Type*} [CommRing R] [IsDedekindRing R] (ℓ : R) :
    Ring.HasStableRange 2 (Localization.Away ℓ) :=
  hasStableRange_two_of_isLocalization_isDedekindRing (Submonoid.powers ℓ) (Localization.Away ℓ)
/-- For every Dedekind ring `R` and `ℓ : R`, `Ring.bassStableRank (Localization.Away ℓ) ≤ 2`. -/
theorem bassStableRank_localizationAway_le_two {R : Type*} [CommRing R] [IsDedekindRing R]
    (ℓ : R) : Ring.bassStableRank (Localization.Away ℓ) ≤ 2 :=
  Ring.bassStableRank_le_two_iff.mpr (hasStableRange_two_localizationAway ℓ)
private lemma det_eq_one_of_mem_elementary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] {g : GL ι R} (hg : g ∈ TauCeti.elementarySubgroup ι R) :
    Matrix.GeneralLinearGroup.det g = 1 :=
  (TauCeti.elementarySubgroup_le_iff.mpr fun _ _ _ _ ↦ MonoidHom.mem_ker.mpr (by simp)) hg
private lemma isRightUnimodularRow_gl_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [Ring R] (g : GL ι R) (i : ι) :
    Matrix.IsRightUnimodularRow R ((g : Matrix ι ι R) i) :=
  Matrix.isRightUnimodularRow_iff.mpr ⟨fun j ↦ ((g⁻¹ : GL ι R) : Matrix ι ι R) j i, by
    simpa [Matrix.mul_apply, dotProduct] using
      congrArg (fun M : Matrix ι ι R ↦ M i i) (Units.mul_inv g)⟩
private lemma euclidean_row_two_reduce_zero {D : Type*} [EuclideanDomain D] (a b : D) :
    ∃ g : D, Matrix.ElementaryRowEquiv D ![a, b] ![g, 0] := by
  classical
  by_cases hd : EuclideanDomain.gcd a b = 0
  · obtain ⟨rfl, rfl⟩ := EuclideanDomain.gcd_eq_zero_iff.mp hd
    exact ⟨0, Matrix.ElementaryRowEquiv.refl _⟩
  · obtain ⟨c₀, hc₀⟩ := EuclideanDomain.gcd_dvd_left a b
    obtain ⟨c₁, hc₁⟩ := EuclideanDomain.gcd_dvd_right a b
    let u : D := EuclideanDomain.gcdA a b
    let v : D := EuclideanDomain.gcdB a b
    have h1 : c₀ * u + c₁ * v = 1 := mul_left_cancel₀ hd (by
      have hbez : EuclideanDomain.gcd a b = a * u + b * v := EuclideanDomain.gcd_eq_gcd_ab a b
      linear_combination -hbez - hc₀ * u - hc₁ * v)
    let P : Matrix.SpecialLinearGroup (Fin 2) D := ⟨Matrix.of ![![c₀, c₁], ![-v, u]], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linear_combination h1⟩
    refine ⟨EuclideanDomain.gcd a b, Matrix.elementaryRowEquiv_iff.mpr
      ⟨P.toGL⁻¹, inv_mem (Ring.IsGE2Ring.mem_elementarySubgroup P), ?_⟩⟩
    have hcoe : (P.toGL : Matrix (Fin 2) (Fin 2) D) = (P : Matrix (Fin 2) (Fin 2) D) := rfl
    have hrow : ![a, b] = EuclideanDomain.gcd a b • Matrix.vecMul (Pi.single 0 (1 : D))
        (P.toGL : Matrix (Fin 2) (Fin 2) D) := funext (Fin.forall_fin_two.mpr
      ⟨by simpa [hcoe, P, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using hc₀,
       by simpa [hcoe, P, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using hc₁⟩)
    rw [hrow, Matrix.smul_vecMul, Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
    exact funext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
private lemma sl2_mem_elementary_of_row_zero_single {S : Type*} [CommRing S]
    {A : Matrix.SpecialLinearGroup (Fin 2) S}
    (heq : Matrix.ElementaryRowEquiv S ((A : Matrix (Fin 2) (Fin 2) S) 0) (Pi.single 0 1)) :
    A.toGL ∈ TauCeti.elementarySubgroup (Fin 2) S := by
  obtain ⟨e, he, herow⟩ := Matrix.elementaryRowEquiv_iff.mp heq
  let M : GL (Fin 2) S := A.toGL * e
  have hM00 : (M : Matrix (Fin 2) (Fin 2) S) 0 0 = 1 := by
    simpa [M, Units.val_mul, Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun herow 0
  have hM01 : (M : Matrix (Fin 2) (Fin 2) S) 0 1 = 0 := by
    simpa [M, Units.val_mul, Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun herow 1
  have hM11 : (M : Matrix (Fin 2) (Fin 2) S) 1 1 = 1 := by
    have hM_det : (M : Matrix (Fin 2) (Fin 2) S).det = 1 := by
      have hdet_e : (e : Matrix (Fin 2) (Fin 2) S).det = 1 := by
        simpa [Matrix.GeneralLinearGroup.val_det_apply] using
          congrArg Units.val (det_eq_one_of_mem_elementary he)
      simp [M, Units.val_mul, A.prop, hdet_e]
    rwa [Matrix.det_fin_two, hM00, hM01, one_mul, zero_mul, sub_zero] at hM_det
  have hM_eq : M = TauCeti.transvectionUnit (by decide : (1 : Fin 2) ≠ 0)
      ((M : Matrix (Fin 2) (Fin 2) S) 1 0) := Units.ext <| Matrix.ext <| Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨by simp [TauCeti.coe_transvectionUnit_eq_one_add_single, hM00],
      by simp [TauCeti.coe_transvectionUnit_eq_one_add_single, hM01]⟩,
     Fin.forall_fin_two.mpr ⟨by simp [TauCeti.coe_transvectionUnit_eq_one_add_single],
      by simp [TauCeti.coe_transvectionUnit_eq_one_add_single, hM11]⟩⟩
  rw [show A.toGL = M * e⁻¹ by simp [M]]
  exact mul_mem (hM_eq ▸ TauCeti.transvectionUnit_mem_elementarySubgroup _ _) (inv_mem he)
/-- Every localization `S = M⁻¹D` of a Euclidean domain `D` is a Cohn `GE₂`-ring. -/
theorem isGE2Ring_of_isLocalization_euclideanDomain {D : Type*} [EuclideanDomain D]
    (M : Submonoid D) (S : Type*) [CommRing S] [Algebra D S] [IsLocalization M S] :
    Ring.IsGE2Ring S := Ring.isGE2Ring_iff.mpr fun A ↦ by
  let r : Fin 2 → S := (A : Matrix (Fin 2) (Fin 2) S) 0
  obtain ⟨⟨a₀, s₀⟩, h₀⟩ := IsLocalization.surj M (r 0)
  obtain ⟨⟨a₁, s₁⟩, h₁⟩ := IsLocalization.surj M (r 1)
  let um : Sˣ := (IsLocalization.map_units S (s₀ * s₁)).unit
  have hr₀ : r 0 = ↑um⁻¹ * algebraMap D S (a₀ * s₁.1) := um.eq_inv_mul_iff_mul_eq.mpr (by
    rw [IsUnit.unit_spec, Submonoid.coe_mul, map_mul, map_mul, mul_comm (algebraMap D S s₀.1 * _),
      ← mul_assoc, h₀])
  have hr₁ : r 1 = ↑um⁻¹ * algebraMap D S (a₁ * s₀.1) := um.eq_inv_mul_iff_mul_eq.mpr (by
    rw [IsUnit.unit_spec, Submonoid.coe_mul, map_mul, map_mul, mul_comm (algebraMap D S s₀.1),
      mul_comm (algebraMap D S s₁.1 * _), ← mul_assoc, h₁])
  obtain ⟨g, hg⟩ := euclidean_row_two_reduce_zero (a₀ * s₁.1) (a₁ * s₀.1)
  obtain ⟨eS, heS, heS_eq⟩ := Matrix.elementaryRowEquiv_iff.mp (hg.map (algebraMap D S))
  have hreq : Matrix.ElementaryRowEquiv S r ![↑um⁻¹ * algebraMap D S g, 0] := by
    refine Matrix.elementaryRowEquiv_iff.mpr ⟨eS, heS, ?_⟩
    have hr_smul : r = (↑um⁻¹ : S) • (algebraMap D S ∘ ![a₀ * s₁.1, a₁ * s₀.1]) :=
      funext (Fin.forall_fin_two.mpr ⟨hr₀, hr₁⟩)
    rw [hr_smul, Matrix.smul_vecMul, heS_eq]
    exact funext (Fin.forall_fin_two.mpr ⟨rfl, by simp⟩)
  exact sl2_mem_elementary_of_row_zero_single (hreq.trans
    (Matrix.elementaryRowEquiv_single_of_eq_zero 0 (k₀ := 1)
      (hreq.isRightUnimodularRow_iff.mp (isRightUnimodularRow_gl_row A.toGL 0)) rfl))
/-- For every Euclidean domain `D` and `ℓ : D`, `Localization.Away ℓ` is a Cohn `GE₂`-ring. -/
theorem isGE2Ring_localizationAway_of_euclideanDomain {D : Type*} [EuclideanDomain D] (ℓ : D) :
    Ring.IsGE2Ring (Localization.Away ℓ) :=
  isGE2Ring_of_isLocalization_euclideanDomain (Submonoid.powers ℓ) (Localization.Away ℓ)
/-- The terminal standard basis vector `e_{n+1} = (0, …, 0, 1)` in `Fin (n + 1) → R`. -/
@[expose] def lastBasisVec (n : ℕ) (R : Type*) [Zero R] [One R] : Fin (n + 1) → R :=
  Pi.single (Fin.last n) 1
private lemma vecMul_lastBasisVec_of_eq {n : ℕ} {R : Type*} [Ring R]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : M (Fin.last n) = lastBasisVec n R) :
    Matrix.vecMul (lastBasisVec n R) M = lastBasisVec n R := funext fun j ↦ by
  rw [Matrix.vecMul, dotProduct, Fintype.sum_eq_single (Fin.last n)]
  · simpa [lastBasisVec] using congrFun hM j
  · intro k hk
    rw [show lastBasisVec n R k = 0 from Pi.single_eq_of_ne hk 1, zero_mul]
/-- The upper affine parabolic subgroup `Affₙ(R) ≤ GL_{n+1}(R)` fixing row `lastBasisVec n R`. -/
def affineParabolicSubgroup (n : ℕ) (R : Type*) [Ring R] : Subgroup (GL (Fin (n + 1)) R) :=
  ⟨⟨⟨{g | (g : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) = lastBasisVec n R},
      by
        intro g h hg hh
        change Matrix.vecMul ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n))
          (h : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = lastBasisVec n R
        exact hg ▸ vecMul_lastBasisVec_of_eq hh⟩,
    funext fun _ ↦ by simp [lastBasisVec, Matrix.one_apply, Pi.single_apply, eq_comm]⟩,
  by
    intro g hg
    have hmul : Matrix.vecMul
        (((g⁻¹ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n))
        (g : Matrix (Fin (n + 1)) (Fin (n + 1)) R) =
        Matrix.vecMul (lastBasisVec n R) (g : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
      rw [vecMul_lastBasisVec_of_eq hg]
      ext j
      simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, lastBasisVec, Matrix.one_apply,
        Pi.single_apply, eq_comm] using
        congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) R ↦ M (Fin.last n) j) (Units.inv_mul g)
    simpa [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one] using congrArg
      (fun v ↦ Matrix.vecMul v ((g⁻¹ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R))
      hmul⟩
/-- Membership in `affineParabolicSubgroup n R` iff last row equals `lastBasisVec n R`. -/
@[scoped simp]
theorem mem_affineParabolicSubgroup_iff {n : ℕ} {R : Type*} [Ring R] {g : GL (Fin (n + 1)) R} :
    g ∈ affineParabolicSubgroup n R ↔
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) = lastBasisVec n R := Iff.rfl
/-- Upper-right unipotent column shear `Uₙ(v) ∈ GL_{n+1}(R)` associated to `v : Fin n → R`. -/
def upperColumnShear {n : ℕ} {R : Type*} [Ring R] (v : Fin n → R) : GL (Fin (n + 1)) R :=
  finSumFinEquiv.reindexGL R (Matrix.upperBlockGL (Matrix.of fun (i : Fin n) (_ : Fin 1) ↦ v i))
/-- Every `upperColumnShear v` belongs to `TauCeti.elementarySubgroup (Fin (n + 1)) R`. -/
theorem upperColumnShear_mem_elementarySubgroup {n : ℕ} {R : Type*} [Ring R] (v : Fin n → R) :
    upperColumnShear v ∈ TauCeti.elementarySubgroup (Fin (n + 1)) R := by
  rw [← finSumFinEquiv.map_reindexGL_elementarySubgroup (A := R)]
  exact ⟨_, Matrix.upperBlockGL_mem_elementarySubgroup _, rfl⟩
/-- Every `upperColumnShear v` belongs to `affineParabolicSubgroup n R`. -/
theorem upperColumnShear_mem_affineParabolicSubgroup {n : ℕ} {R : Type*} [Ring R]
    (v : Fin n → R) : upperColumnShear v ∈ affineParabolicSubgroup n R :=
  mem_affineParabolicSubgroup_iff.mpr <| funext <| Fin.lastCases
    (by simp [upperColumnShear, Equiv.coe_reindexGL, lastBasisVec])
    (fun _ ↦ by simp [upperColumnShear, Equiv.coe_reindexGL, lastBasisVec])
private lemma upperColumnShear_two_zero_two {R : Type*} [Ring R] (a b : R) :
    (upperColumnShear (![a, b] : Fin 2 → R) : Matrix (Fin 3) (Fin 3) R) 0 2 = a := by
  have h0 : (@finSumFinEquiv 2 1).symm (0 : Fin 3) = Sum.inl (0 : Fin 2) := by decide
  have h2 : (@finSumFinEquiv 2 1).symm (2 : Fin 3) = Sum.inr (0 : Fin 1) := by decide
  simp [upperColumnShear, Equiv.coe_reindexGL, h0, h2]
/-- Concrete producer on `ℤ`: `upperColumnShear ![1, 0] ∈ affineParabolicSubgroup 2 ℤ`. -/
theorem intUpperShear_mem_affineParabolicSubgroup :
    upperColumnShear (![1, 0] : Fin 2 → ℤ) ∈ affineParabolicSubgroup 2 ℤ ∧
      (upperColumnShear (![1, 0] : Fin 2 → ℤ) : Matrix (Fin 3) (Fin 3) ℤ) 0 2 = 1 :=
  ⟨upperColumnShear_mem_affineParabolicSubgroup _, upperColumnShear_two_zero_two 1 0⟩
/-- Concrete producer on `ℤ[1/2]`: `upperColumnShear ![1, 0] ∈ affineParabolicSubgroup 2 ℤ[1/2]`. -/
theorem dyadicUpperShear_mem_affineParabolicSubgroup :
    upperColumnShear (![1, 0] : Fin 2 → Localization.Away (2 : ℤ)) ∈
      affineParabolicSubgroup 2 (Localization.Away (2 : ℤ)) ∧
    (upperColumnShear (![1, 0] : Fin 2 → Localization.Away (2 : ℤ)) :
      Matrix (Fin 3) (Fin 3) (Localization.Away (2 : ℤ))) 0 2 = 1 :=
  ⟨upperColumnShear_mem_affineParabolicSubgroup _, upperColumnShear_two_zero_two 1 0⟩
/-- The contragredient automorphism `g ↦ (gᵀ)⁻¹` on `GL ι R` over a commutative ring `R`. -/
def contragredientGL (ι : Type*) [Fintype ι] [DecidableEq ι] (R : Type*) [CommRing R] :
    GL ι R ≃* GL ι R where
  toFun g := ⟨(↑g⁻¹ : Matrix ι ι R).transpose, (g : Matrix ι ι R).transpose,
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  invFun g := ⟨(↑g⁻¹ : Matrix ι ι R).transpose, (g : Matrix ι ι R).transpose,
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  left_inv _ := Units.ext (by simp)
  right_inv _ := Units.ext (by simp)
  map_mul' g h := Units.ext (by
    change (↑(g * h)⁻¹ : Matrix ι ι R).transpose =
      (↑g⁻¹ : Matrix ι ι R).transpose * (↑h⁻¹ : Matrix ι ι R).transpose
    rw [show (g * h)⁻¹ = h⁻¹ * g⁻¹ by group, Units.val_mul, Matrix.transpose_mul])
/-- The contragredient automorphism maps `TauCeti.elementarySubgroup ι R` onto itself. -/
theorem map_contragredientGL_elementarySubgroup (ι : Type*) [Fintype ι] [DecidableEq ι]
    (R : Type*) [CommRing R] :
    (TauCeti.elementarySubgroup ι R).map (contragredientGL ι R).toMonoidHom =
      TauCeti.elementarySubgroup ι R := by
  have hle : (TauCeti.elementarySubgroup ι R).map (contragredientGL ι R).toMonoidHom ≤
      TauCeti.elementarySubgroup ι R := Subgroup.map_le_iff_le_comap.mpr <|
    TauCeti.elementarySubgroup_le_iff.mpr fun i j hij a ↦ by
      have htr : contragredientGL ι R (TauCeti.transvectionUnit hij a) =
          TauCeti.transvectionUnit hij.symm (-a) := Units.ext (by
        change (↑(TauCeti.transvectionUnit hij a)⁻¹ : Matrix ι ι R).transpose = _
        rw [TauCeti.transvectionUnit_inv, TauCeti.coe_transvectionUnit_eq_one_add_single,
          TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.transpose_add,
          Matrix.transpose_one, Matrix.transpose_single])
      rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, htr]
      exact TauCeti.transvectionUnit_mem_elementarySubgroup hij.symm (-a)
  exact le_antisymm hle fun g hg ↦
    ⟨contragredientGL ι R g, hle ⟨g, hg, rfl⟩, (contragredientGL ι R).right_inv g⟩
private lemma vecMul_single_zero_weyl_last {n : ℕ} (R : Type*) [Ring R]
    (hij : (0 : Fin (n + 1)) ≠ Fin.last n) :
    Matrix.vecMul (Pi.single (0 : Fin (n + 1)) (1 : R))
      ((TauCeti.transvectionWeylElement hij : GL (Fin (n + 1)) R) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) R) = lastBasisVec n R := by
  rw [TauCeti.transvectionWeylElement_def, Units.val_mul, Units.val_mul, ← Matrix.vecMul_vecMul,
    ← Matrix.vecMul_vecMul]
  have h1 : Matrix.vecMul (Pi.single (0 : Fin (n + 1)) (1 : R))
      ((TauCeti.transvectionUnit hij (1 : R) : GL (Fin (n + 1)) R) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) R) =
      Function.update (Pi.single (0 : Fin (n + 1)) (1 : R)) (Fin.last n) 1 := by
    rw [Matrix.vecMul_transvectionUnit]
    simp [hij.symm]
  have h2 : Matrix.vecMul (Function.update (Pi.single (0 : Fin (n + 1)) (1 : R)) (Fin.last n) 1)
      ((TauCeti.transvectionUnit hij.symm (-1 : R) : GL (Fin (n + 1)) R) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) R) = lastBasisVec n R := by
    rw [Matrix.vecMul_transvectionUnit]
    ext k
    by_cases hk0 : k = 0
    · simp [hk0, hij, lastBasisVec]
    · by_cases hkl : k = Fin.last n
      · simp [hkl, hij.symm, lastBasisVec]
      · simp [hk0, hkl, lastBasisVec]
  rw [h1, h2, Matrix.vecMul_transvectionUnit]
  ext k
  by_cases hkl : k = Fin.last n
  · simp [hkl, hij, lastBasisVec]
  · simp [hkl]
/-- Over `R` with `HasStableRange 2` and `n ≥ 2`, `E_{n+1}(R)` acts transitively on rows. -/
theorem exists_elementary_vecMul_eq_lastBasisVec {R : Type*} [CommRing R] [Ring.HasStableRange 2 R]
    {n : ℕ} (hn : 2 ≤ n) {v : Fin (n + 1) → R} (hv : Module.IsUnimodular R v) :
    ∃ e ∈ TauCeti.elementarySubgroup (Fin (n + 1)) R,
      Matrix.vecMul v (e : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = lastBasisVec n R := by
  obtain ⟨e₀, he₀, he₀_eq⟩ := Matrix.elementaryRowEquiv_iff.mp
    (Matrix.elementaryRowEquiv_single_of_hasStableRange (d := 2) (by decide) (by omega) hv)
  have hij : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦ by
    have hval := congrArg Fin.val h
    simp at hval
    omega
  refine ⟨e₀ * TauCeti.transvectionWeylElement hij,
    mul_mem he₀ (TauCeti.transvectionWeylElement_mem_elementarySubgroup hij), ?_⟩
  rw [Units.val_mul, ← Matrix.vecMul_vecMul, he₀_eq]
  exact vecMul_single_zero_weyl_last R hij
/-- Over `R` with `HasStableRange 2` and `n ≥ 2`, `E_{n+1}(R)` acts transitively on columns. -/
theorem exists_elementary_mulVec_eq_lastBasisVec {R : Type*} [CommRing R] [Ring.HasStableRange 2 R]
    {n : ℕ} (hn : 2 ≤ n) {v : Fin (n + 1) → R} (hv : Module.IsUnimodular R v) :
    ∃ e ∈ TauCeti.elementarySubgroup (Fin (n + 1)) R,
      (e : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *ᵥ v = lastBasisVec n R := by
  obtain ⟨e₀, he₀, he₀_eq⟩ := exists_elementary_vecMul_eq_lastBasisVec hn hv
  refine ⟨(contragredientGL (Fin (n + 1)) R e₀)⁻¹, inv_mem ?_, ?_⟩
  · rw [← map_contragredientGL_elementarySubgroup (Fin (n + 1)) R]
    exact ⟨e₀, he₀, rfl⟩
  · change (e₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) R).transpose *ᵥ v = lastBasisVec n R
    rwa [Matrix.mulVec_transpose]

/-! ## 2. Block-diagonal stabilization tower and group homology functoriality -/

/-- Step block-diagonal stabilization `GLₙ(R) →* GL_{n+1}(R)` sending `g ↦ diag(g, 1)`. -/
noncomputable def glStabilize (n : ℕ) (R : Type u) [Ring R] :
    GL (Fin n) R →* GL (Fin (n + 1)) R := TauCeti.stabilizeGL R (Nat.le_succ n)
/-- Multi-step block-diagonal stabilization `GLₙ(R) →* GL_N(R)` for `n ≤ N`. -/
noncomputable def glStabilizeLe {n N : ℕ} (h : n ≤ N) (R : Type u) [Ring R] :
    GL (Fin n) R →* GL (Fin N) R := TauCeti.stabilizeGL R h
/-- Colimit inclusion `GLₙ(R) →* GL(R)` into `TauCeti.StableGeneralLinearGroup R`. -/
noncomputable def glToStable (n : ℕ) (R : Type u) [Ring R] :
    GL (Fin n) R →* TauCeti.StableGeneralLinearGroup R := TauCeti.StableGeneralLinearGroup.of R n
/-- Embedding `ηₙ : Rˣ →* GLₙ(R)` (`n ≥ 1`) placing a unit in the `(0, 0)`-slot. -/
noncomputable def unitsToGL (n : ℕ) (hn : 1 ≤ n) (R : Type u) [Ring R] : Rˣ →* GL (Fin n) R :=
  (glStabilizeLe hn R).comp (PaperLib.Algebra.KTheory.glOfUnits R)
/-- Step stabilization on group abelianizations `GLₙ(R)ᵃᵇ →* GL_{n+1}(R)ᵃᵇ`. -/
noncomputable def abStabilize (n : ℕ) (R : Type u) [Ring R] :
    Group.Abelianization (GL (Fin n) R) →* Group.Abelianization (GL (Fin (n + 1)) R) :=
  Group.Abelianization.map (glStabilize n R)
/-- Stabilization from `GLₙ(R)ᵃᵇ` into stable `AlgebraicK1 R = GL(R)ᵃᵇ`. -/
noncomputable def abToK1 (n : ℕ) (R : Type u) [Ring R] :
    Group.Abelianization (GL (Fin n) R) →* TauCeti.AlgebraicK1 R := Group.Abelianization.map
      (glToStable n R)
/-- Determinant homomorphism `GLₙ(R)ᵃᵇ →* Rˣ` over a commutative ring `R`. -/
noncomputable def abDet (n : ℕ) (R : Type u) [CommRing R] :
    Group.Abelianization (GL (Fin n) R) →* Rˣ := Group.Abelianization.lift
      Matrix.GeneralLinearGroup.det
/-- Unit section `Rˣ →* GLₙ(R)ᵃᵇ` (`n ≥ 1`). -/
noncomputable def unitsToAb (n : ℕ) (hn : 1 ≤ n) (R : Type u) [Ring R] :
    Rˣ →* Group.Abelianization (GL (Fin n) R) := Group.Abelianization.of.comp (unitsToGL n hn R)
/-- Trivial `k`-linear representation of `GLₙ(R)` on a `k`-module `A`. -/
noncomputable abbrev trivialGLRep (k : Type u) [CommRing k] (n : ℕ) (R : Type u) [Ring R]
    (A : Type u) [AddCommGroup A] [Module k A] : Rep k (GL (Fin n) R) :=
  Rep.trivial k (GL (Fin n) R) A
/-- Trivial `k`-linear representation of `StableGeneralLinearGroup R` on a `k`-module `A`. -/
noncomputable abbrev trivialStableGLRep (k : Type u) [CommRing k] (R : Type u) [Ring R]
    (A : Type u) [AddCommGroup A] [Module k A] : Rep k (TauCeti.StableGeneralLinearGroup R) :=
  Rep.trivial k (TauCeti.StableGeneralLinearGroup R) A
/-- Canonical identity intertwining map `Rep.trivial k G A ⟶ Rep.res f (Rep.trivial k H A)`. -/
noncomputable def trivialResHom (k : Type u) [CommRing k] {G H : Type u} [Group G] [Group H]
    (f : G →* H) (A : Type u) [AddCommGroup A] [Module k A] :
    Rep.trivial k G A ⟶ Rep.res f (Rep.trivial k H A) := Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
/-- Step group-homology stabilization `Hₘ(GLₙ(R), A) ⟶ Hₘ(GL_{n+1}(R), A)`. -/
noncomputable def glHomologyStabilize (k : Type u) [CommRing k] (n : ℕ) (R : Type u) [Ring R]
    (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) :
    groupHomology (trivialGLRep k n R A) m ⟶ groupHomology (trivialGLRep k (n + 1) R A) m :=
  groupHomology.map (glStabilize n R) (trivialResHom k (glStabilize n R) A) m
/-- Multi-step group-homology stabilization `Hₘ(GLₙ(R), A) ⟶ Hₘ(GL_N(R), A)` for `n ≤ N`. -/
noncomputable def glHomologyStabilizeLe (k : Type u) [CommRing k] {n N : ℕ} (h : n ≤ N)
    (R : Type u) [Ring R] (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) :
    groupHomology (trivialGLRep k n R A) m ⟶ groupHomology (trivialGLRep k N R A) m :=
  groupHomology.map (glStabilizeLe h R) (trivialResHom k (glStabilizeLe h R) A) m
/-- Group-homology colimit stabilization `Hₘ(GLₙ(R), A) ⟶ Hₘ(GL(R), A)`. -/
noncomputable def glHomologyToStable (k : Type u) [CommRing k] (n : ℕ) (R : Type u) [Ring R]
    (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) :
    groupHomology (trivialGLRep k n R A) m ⟶ groupHomology (trivialStableGLRep k R A) m :=
  groupHomology.map (glToStable n R) (trivialResHom k (glToStable n R) A) m

/-- Reflexive stabilization `glStabilizeLe (le_refl n) R` is the identity homomorphism. -/
@[scoped simp]
theorem glStabilizeLe_refl (n : ℕ) (R : Type u) [Ring R] :
    glStabilizeLe (le_refl n) R = MonoidHom.id (GL (Fin n) R) := TauCeti.stabilizeGL_refl n
/-- Transitivity of `glStabilizeLe` along `n ≤ N ≤ L`. -/
@[scoped simp]
theorem glStabilizeLe_trans {n N L : ℕ} (h₁ : n ≤ N) (h₂ : N ≤ L) (R : Type u) [Ring R] :
    (glStabilizeLe h₂ R).comp (glStabilizeLe h₁ R) = glStabilizeLe (h₁.trans h₂) R :=
  MonoidHom.ext (TauCeti.stabilizeGL_stabilizeGL h₁ h₂)
/-- Colimit inclusion commutes with step stabilization `glStabilize`. -/
@[scoped simp]
theorem glToStable_comp_glStabilize (n : ℕ) (R : Type u) [Ring R] :
    (glToStable (n + 1) R).comp (glStabilize n R) = glToStable n R :=
  TauCeti.StableGeneralLinearGroup.of_comp_stabilizeGL (Nat.le_succ n)
/-- Multi-step stabilization preserves the determinant over any commutative ring `R`. -/
@[scoped simp]
theorem det_glStabilizeLe {R : Type u} [CommRing R] {n N : ℕ} (h : n ≤ N) (g : GL (Fin n) R) :
    Matrix.GeneralLinearGroup.det (glStabilizeLe h R g) = Matrix.GeneralLinearGroup.det g :=
  TauCeti.det_stabilizeGL h g
/-- The determinant of `unitsToGL n hn R u` is `u` for every `n ≥ 1`. -/
@[scoped simp]
theorem det_unitsToGL {R : Type u} [CommRing R] (n : ℕ) (hn : 1 ≤ n) (u : Rˣ) :
    Matrix.GeneralLinearGroup.det (unitsToGL n hn R u) = u := by
  change Matrix.GeneralLinearGroup.det
    (glStabilizeLe hn R (PaperLib.Algebra.KTheory.glOfUnits R u)) = u
  rw [det_glStabilizeLe, PaperLib.Algebra.KTheory.det_glOfUnits]
/-- `abDet n R` retracts `unitsToAb n hn R` for every `n ≥ 1`. -/
@[scoped simp]
theorem abDet_comp_unitsToAb (n : ℕ) (hn : 1 ≤ n) (R : Type u) [CommRing R] :
    (abDet n R).comp (unitsToAb n hn R) = MonoidHom.id Rˣ := MonoidHom.ext fun u ↦ by
  change Group.Abelianization.lift Matrix.GeneralLinearGroup.det
    (Group.Abelianization.of (unitsToGL n hn R u)) = u
  rw [Group.Abelianization.lift_apply_of, det_unitsToGL]
/-- `unitsToAb n hn R : Rˣ →* Abelianization (GL (Fin n) R)` is split-injective for `n ≥ 1`. -/
theorem unitsToAb_injective (n : ℕ) (hn : 1 ≤ n) (R : Type u) [CommRing R] :
    Function.Injective (unitsToAb n hn R) := fun _ _ huv ↦ by
  simpa [← MonoidHom.comp_apply, abDet_comp_unitsToAb] using congrArg (abDet n R) huv
/-- Reflexive group-homology stabilization `glHomologyStabilizeLe` is the identity morphism. -/
@[scoped simp]
theorem glHomologyStabilizeLe_refl (k : Type u) [CommRing k] (n : ℕ) (R : Type u) [Ring R]
    (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) :
    glHomologyStabilizeLe k (le_refl n) R A m = 𝟙 _ := by
  dsimp only [glHomologyStabilizeLe]
  rw [groupHomology.map_congr (glStabilizeLe_refl n R)
    (rfl : (Rep.Hom.hom _).toLinearMap = (Rep.Hom.hom (𝟙 (trivialGLRep k n R A))).toLinearMap) m,
    groupHomology.map_id]
/-- Functorial composition of `glHomologyStabilizeLe` along `n ≤ N ≤ L`. -/
theorem glHomologyStabilizeLe_trans (k : Type u) [CommRing k] {n N L : ℕ} (h₁ : n ≤ N)
    (h₂ : N ≤ L) (R : Type u) [Ring R] (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) :
    glHomologyStabilizeLe k h₁ R A m ≫ glHomologyStabilizeLe k h₂ R A m =
      glHomologyStabilizeLe k (h₁.trans h₂) R A m := by
  dsimp only [glHomologyStabilizeLe]
  rw [← groupHomology.map_comp]
  exact groupHomology.map_congr (glStabilizeLe_trans h₁ h₂ R) rfl m
/-- Step homology stabilization `glHomologyStabilize` commutes with `glHomologyToStable`. -/
@[scoped simp]
theorem glHomologyStabilize_comp_toStable (k : Type u) [CommRing k] (n : ℕ) (R : Type u) [Ring R]
    (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) :
    glHomologyStabilize k n R A m ≫ glHomologyToStable k (n + 1) R A m =
      glHomologyToStable k n R A m := by
  dsimp only [glHomologyStabilize, glHomologyToStable]
  rw [← groupHomology.map_comp]
  exact groupHomology.map_congr (glToStable_comp_glStabilize n R) rfl m
/-- Every block-diagonal stabilization `glStabilize n R g` lies in `affineParabolicSubgroup n R`. -/
theorem glStabilize_mem_affineParabolicSubgroup {R : Type*} [Ring R] (n : ℕ) (g : GL (Fin n) R) :
    glStabilize n R g ∈ affineParabolicSubgroup n R := mem_affineParabolicSubgroup_iff.mpr <|
  funext fun j ↦ by
    change (TauCeti.stabilizeGL R (Nat.le_succ n) g :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) j = _
    rw [TauCeti.coe_stabilizeGL_apply]
    simp [lastBasisVec, Matrix.one_apply, Pi.single_apply, eq_comm]
private lemma parabolic_subblock_mul {R : Type*} [Ring R] {n : ℕ}
    {P Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hPQ : P * Q = 1)
    (hQ : Q (Fin.last n) = lastBasisVec n R) :
    (Matrix.of fun i j : Fin n ↦ P i.castSucc j.castSucc) *
      (Matrix.of fun i j : Fin n ↦ Q i.castSucc j.castSucc) = 1 := Matrix.ext fun i j ↦ by
  have hid := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) R ↦
    M i.castSucc j.castSucc) hPQ
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply] at hid
  have h0 : Q (Fin.last n) j.castSucc = 0 := by simpa [lastBasisVec] using congrFun hQ j.castSucc
  rw [h0, mul_zero, add_zero] at hid
  simpa [Matrix.mul_apply, Matrix.one_apply] using hid
/-- Every `p ∈ affineParabolicSubgroup n R` decomposes as `glStabilize n R g₀ * upperColumnShear v`.
-/
theorem exists_glStabilize_mul_upperColumnShear {R : Type*} [Ring R]
    {n : ℕ} {p : GL (Fin (n + 1)) R} (hp : p ∈ affineParabolicSubgroup n R) :
    ∃ (g₀ : GL (Fin n) R) (v : Fin n → R), p = glStabilize n R g₀ * upperColumnShear v := by
  have hp_inv : p⁻¹ ∈ affineParabolicSubgroup n R := inv_mem hp
  rw [mem_affineParabolicSubgroup_iff] at hp hp_inv
  let A : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦
    (p : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc j.castSucc
  let B : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦
    ((p⁻¹ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc j.castSucc
  have hAB : A * B = 1 := parabolic_subblock_mul (Units.mul_inv p) hp_inv
  let g₀ : GL (Fin n) R := ⟨A, B, hAB, parabolic_subblock_mul (Units.inv_mul p) hp⟩
  let w : Fin n → R := fun i ↦ (p : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc (Fin.last n)
  let v : Fin n → R := B *ᵥ w
  have hAv : A *ᵥ v = w := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  refine ⟨g₀, v, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
  change (p : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j =
    ((TauCeti.stabilizeGL R (Nat.le_succ n) g₀ * upperColumnShear v : GL (Fin (n + 1)) R) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j
  rw [TauCeti.stabilizeGL_eq_reindexGL_fromBlocksGL n 1 g₀, upperColumnShear, ← map_mul,
    Equiv.coe_reindexGL, Units.val_mul, TauCeti.coe_fromBlocksGL, Matrix.coe_upperBlockGL,
    Matrix.fromBlocks_multiply]
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · have hl : (p : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) (Fin.last n) = 1 := by
        simpa [lastBasisVec] using congrFun hp (Fin.last n)
      simp [hl]
    · have hl : (p : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) j₀.castSucc = 0 := by
        simpa [lastBasisVec] using congrFun hp j₀.castSucc
      simp [hl]
  · refine Fin.lastCases ?_ (fun _ ↦ by simp [g₀, Matrix.mul_one, A]) j
    have hw_eq : (A * Matrix.of fun (r : Fin n) (_ : Fin 1) ↦ v r) i₀ 0 = w i₀ := by
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hAv i₀
    simpa [w, g₀] using hw_eq.symm
/-- Right-factorization `GL_{n+1}(R) = ι_n(GL_n(R)) · E_{n+1}(R)` for `n ≥ 2` when `sr(R) ≤ 2`. -/
theorem exists_glStabilize_mul_elementary_of_hasStableRange_two {R : Type*} [CommRing R]
    [Ring.HasStableRange 2 R] {n : ℕ} (hn : 2 ≤ n) (g : GL (Fin (n + 1)) R) :
    ∃ g₀ : GL (Fin n) R, ∃ e ∈ TauCeti.elementarySubgroup (Fin (n + 1)) R,
      g = glStabilize n R g₀ * e := by
  obtain ⟨e₁, he₁, he₁_eq⟩ := exists_elementary_vecMul_eq_lastBasisVec hn
    (Matrix.isRightUnimodularRow_iff_isUnimodular.mp (isRightUnimodularRow_gl_row g (Fin.last n)))
  have hmem : g * e₁ ∈ affineParabolicSubgroup n R := mem_affineParabolicSubgroup_iff.mpr <|
    funext fun j ↦ by
      simpa [Units.val_mul, Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun he₁_eq j
  obtain ⟨g₀, v, hfac⟩ := exists_glStabilize_mul_upperColumnShear
    hmem
  refine ⟨g₀, upperColumnShear v * e₁⁻¹,
    mul_mem (upperColumnShear_mem_elementarySubgroup v) (inv_mem he₁), ?_⟩
  calc g = (g * e₁) * e₁⁻¹ := by group
    _ = glStabilize n R g₀ * (upperColumnShear v * e₁⁻¹) := by rw [hfac, mul_assoc]
/-- Left-factorization `GL_{n+1}(R) = E_{n+1}(R) · ι_n(GL_n(R))` for `n ≥ 2` when `sr(R) ≤ 2`. -/
theorem exists_elementary_mul_glStabilize_of_hasStableRange_two {R : Type*} [CommRing R]
    [Ring.HasStableRange 2 R] {n : ℕ} (hn : 2 ≤ n) (g : GL (Fin (n + 1)) R) :
    ∃ g₀ : GL (Fin n) R, ∃ e ∈ TauCeti.elementarySubgroup (Fin (n + 1)) R,
      g = e * glStabilize n R g₀ := by
  obtain ⟨h₀, e₀, he₀, hg_inv⟩ := exists_glStabilize_mul_elementary_of_hasStableRange_two hn g⁻¹
  refine ⟨h₀⁻¹, e₀⁻¹, inv_mem he₀, ?_⟩
  calc g = (g⁻¹)⁻¹ := (inv_inv g).symm
    _ = (glStabilize n R h₀ * e₀)⁻¹ := by rw [hg_inv]
    _ = e₀⁻¹ * (glStabilize n R h₀)⁻¹ := by group
    _ = e₀⁻¹ * glStabilize n R h₀⁻¹ := by rw [map_inv]
private lemma exists_glStabilizeLe_mul_elementary {R : Type*} [CommRing R] [Ring.HasStableRange 2 R]
    {n N : ℕ} (hn : 2 ≤ n) (h : n ≤ N) (u : GL (Fin N) R) :
    ∃ g : GL (Fin n) R, ∃ e ∈ TauCeti.elementarySubgroup (Fin N) R,
      u = glStabilizeLe h R g * e := by
  obtain ⟨d, rfl⟩ : ∃ d, N = n + d := ⟨N - n, by omega⟩
  induction d with
  | zero => exact ⟨u, 1, one_mem _, by simp⟩
  | succ d ih =>
    obtain ⟨g₁, e₁, he₁, rfl⟩ :=
      exists_glStabilize_mul_elementary_of_hasStableRange_two (n := n + d) (by omega) u
    obtain ⟨g, e₀, he₀, rfl⟩ := ih (Nat.le_add_right n d) g₁
    have he₀' : glStabilize (n + d) R e₀ ∈ TauCeti.elementarySubgroup (Fin (n + d + 1)) R :=
      TauCeti.map_stabilizeGL_elementarySubgroup_le (Nat.le_succ (n + d)) ⟨e₀, he₀, rfl⟩
    refine ⟨g, glStabilize (n + d) R e₀ * e₁, mul_mem he₀' he₁, ?_⟩
    rw [map_mul, mul_assoc]
    exact congrArg (· * (glStabilize (n + d) R e₀ * e₁))
      (DFunLike.congr_fun (glStabilizeLe_trans (Nat.le_add_right n d) (Nat.le_succ (n + d)) R) g)

/-! ## 3. Unconditional homology stability in degrees zero and one -/

private lemma isIso_trivial_homology_zero (k : Type u) [CommRing k] {G H : Type u}
    [Group G] [Group H] (f : G →* H) (A : Type u) [AddCommGroup A] [Module k A] :
    IsIso (groupHomology.map f (trivialResHom k f A) 0) := by
  have hsq : (groupHomology.H0IsoOfIsTrivial (Rep.trivial k G A)).inv ≫
      groupHomology.map f (trivialResHom k f A) 0 =
      (groupHomology.H0IsoOfIsTrivial (Rep.trivial k H A)).inv := by
    rw [groupHomology.H0IsoOfIsTrivial_inv_eq_π, groupHomology.H0IsoOfIsTrivial_inv_eq_π,
      groupHomology.H0π_comp_map]
    ext
    rfl
  have heq : groupHomology.map f (trivialResHom k f A) 0 =
      (groupHomology.H0IsoOfIsTrivial (Rep.trivial k G A)).hom ≫
        (groupHomology.H0IsoOfIsTrivial (Rep.trivial k H A)).inv := by
    rw [← cancel_epi (groupHomology.H0IsoOfIsTrivial (Rep.trivial k G A)).inv,
      Iso.inv_hom_id_assoc, hsq]
  rw [heq]
  infer_instance
/-- Unconditional `H₀` stability: `glHomologyStabilize k n R A 0` is an isomorphism for `n ≥ 0`. -/
theorem isIso_glHomologyStabilize_zero (k : Type u) [CommRing k] (n : ℕ) (R : Type u) [Ring R]
    (A : Type u) [AddCommGroup A] [Module k A] : IsIso (glHomologyStabilize k n R A 0) :=
  isIso_trivial_homology_zero k (glStabilize n R) A
/-- Multi-step degree-zero stabilization `glHomologyStabilizeLe k h R A 0` is an isomorphism. -/
theorem isIso_glHomologyStabilizeLe_zero (k : Type u) [CommRing k] {n N : ℕ} (h : n ≤ N)
    (R : Type u) [Ring R] (A : Type u) [AddCommGroup A] [Module k A] :
    IsIso (glHomologyStabilizeLe k h R A 0) :=
  isIso_trivial_homology_zero k (glStabilizeLe h R) A
/-- Colimit degree-zero stabilization `glHomologyToStable k n R A 0` is an isomorphism. -/
theorem isIso_glHomologyToStable_zero (k : Type u) [CommRing k] (n : ℕ) (R : Type u) [Ring R]
    (A : Type u) [AddCommGroup A] [Module k A] : IsIso (glHomologyToStable k n R A 0) :=
  isIso_trivial_homology_zero k (glToStable n R) A
private noncomputable def abTensorMap {G H : Type u} [Group G] [Group H] (f : G →* H)
    (A : Type u) [AddCommGroup A] :
    Additive (Group.Abelianization G) ⊗[ℤ] A →ₗ[ℤ] Additive (Group.Abelianization H) ⊗[ℤ] A :=
  LinearMap.rTensor A (AddMonoidHom.toIntLinearMap (Group.Abelianization.map f).toAdditive)
private lemma h1AddEquiv_naturality (k : Type u) [CommRing k] {G H : Type u} [Group G] [Group H]
    (f : G →* H) (A : Type u) [AddCommGroup A] [Module k A]
    (x : Additive (Group.Abelianization G) ⊗[ℤ] A) :
    groupHomology.H1AddEquivOfIsTrivial (Rep.trivial k H A)
        (groupHomology.map f (trivialResHom k f A) 1
          ((groupHomology.H1AddEquivOfIsTrivial (Rep.trivial k G A)).symm x)) =
      abTensorMap f A x := by
  let lhs : Additive (Group.Abelianization G) ⊗[ℤ] A →ₗ[ℤ] Additive (Group.Abelianization H) ⊗[ℤ] A
    :=
    AddMonoidHom.toIntLinearMap <|
      (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial k H A)).toAddMonoidHom.comp <|
        ((ModuleCat.Hom.hom (groupHomology.map f (trivialResHom k f A) 1)).toAddMonoidHom).comp <|
          (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial k G A)).symm.toAddMonoidHom
  refine DFunLike.congr_fun (ext' fun z a ↦ ?_ : lhs = abTensorMap f A) x
  obtain ⟨g, rfl⟩ : ∃ g : G, Additive.ofMul (Group.Abelianization.of g) = z := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (commutator G) (Additive.toMul z)
    exact ⟨g, congrArg Additive.ofMul hg⟩
  change groupHomology.H1AddEquivOfIsTrivial (Rep.trivial k H A)
      (groupHomology.map f (trivialResHom k f A) 1
        ((groupHomology.H1AddEquivOfIsTrivial (Rep.trivial k G A)).symm
          (Additive.ofMul (Group.Abelianization.of g) ⊗ₜ[ℤ] a))) = _
  rw [groupHomology.H1AddEquivOfIsTrivial_symm_tmul, groupHomology.H1π_comp_map_apply]
  have hcyc : groupHomology.mapCycles₁ f (trivialResHom k f A)
      ((groupHomology.cycles₁IsoOfIsTrivial (Rep.trivial k G A)).inv (Finsupp.single g a)) =
      (groupHomology.cycles₁IsoOfIsTrivial (Rep.trivial k H A)).inv
        (Finsupp.single (f g) a) := Subtype.ext (by
    rw [groupHomology.coe_mapCycles₁, groupHomology.cycles₁IsoOfIsTrivial_inv_apply,
      groupHomology.cycles₁IsoOfIsTrivial_inv_apply]
    simp [trivialResHom])
  rw [hcyc, groupHomology.H1AddEquivOfIsTrivial_single]
  rfl
private lemma homology_one_surjective_of_ab_surjective (k : Type u) [CommRing k] {G H : Type u}
    [Group G] [Group H] {f : G →* H} (hf : Function.Surjective (Group.Abelianization.map f))
    (A : Type u) [AddCommGroup A] [Module k A] :
    Function.Surjective (groupHomology.map f (trivialResHom k f A) 1) := fun y ↦ by
  have hten : Function.Surjective (abTensorMap f A) := LinearMap.rTensor_surjective A fun z ↦ by
    obtain ⟨x, hx⟩ := hf (Additive.toMul z)
    exact ⟨Additive.ofMul x, congrArg Additive.ofMul hx⟩
  obtain ⟨t, ht⟩ := hten (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial k H A) y)
  refine ⟨(groupHomology.H1AddEquivOfIsTrivial (Rep.trivial k G A)).symm t, ?_⟩
  apply (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial k H A)).injective
  rw [h1AddEquiv_naturality, ht]
private lemma homology_one_bijective_of_ab_bijective (k : Type u) [CommRing k] {G H : Type u}
    [Group G] [Group H] {f : G →* H} (hf : Function.Bijective (Group.Abelianization.map f))
    (A : Type u) [AddCommGroup A] [Module k A] :
    Function.Bijective (groupHomology.map f (trivialResHom k f A) 1) := by
  let eTen : (Additive (Group.Abelianization G) ⊗[ℤ] A) ≃ₗ[ℤ] (Additive (Group.Abelianization H)
    ⊗[ℤ] A) :=
    LinearEquiv.rTensor A
      (AddEquiv.toIntLinearEquiv (MulEquiv.ofBijective (Group.Abelianization.map f) hf).toAdditive)
  have heTen : abTensorMap f A = eTen.toLinearMap := ext' fun _ _ ↦ rfl
  refine ⟨fun u v huv ↦ ?_, homology_one_surjective_of_ab_surjective k hf.2 A⟩
  let eG := groupHomology.H1AddEquivOfIsTrivial (Rep.trivial k G A)
  have h1 : abTensorMap f A (eG u) = abTensorMap f A (eG v) := by
    rw [← h1AddEquiv_naturality k f A (eG u), ← h1AddEquiv_naturality k f A (eG v),
      eG.symm_apply_apply, eG.symm_apply_apply, huv]
  rw [heTen] at h1
  exact eG.injective (eTen.injective h1)
/-- Surjective `Abelianization` stability at `n ≥ 2` when `Ring.HasStableRange 2 R`. -/
theorem abStabilize_surjective_of_hasStableRange_two {R : Type u} [CommRing R]
    [Ring.HasStableRange 2 R] {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (abStabilize n R) := fun y ↦ by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (commutator (GL (Fin (n + 1)) R)) y
  obtain ⟨g₀, e, he, rfl⟩ := exists_glStabilize_mul_elementary_of_hasStableRange_two hn g
  have hcard : 3 ≤ Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin]
    omega
  have he1 : Group.Abelianization.of e = 1 :=
    (QuotientGroup.eq_one_iff e).mpr (TauCeti.elementarySubgroup_le_commutator hcard he)
  refine ⟨Group.Abelianization.of g₀, ?_⟩
  change Group.Abelianization.map (glStabilize n R) (Group.Abelianization.of g₀) =
    Group.Abelianization.of (glStabilize n R g₀ * e)
  rw [Group.Abelianization.map_of, map_mul, he1, mul_one]
/-- Bass `K₁`-surjectivity: `TauCeti.AlgebraicK1.mk R n` is surjective for `n ≥ 2`. -/
theorem mk_algebraicK1_surjective_of_hasStableRange_two {R : Type u} [CommRing R]
    [Ring.HasStableRange 2 R] {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (TauCeti.AlgebraicK1.mk R n) := fun x ↦ by
  obtain ⟨M, u, rfl⟩ := TauCeti.AlgebraicK1.exists_mk x
  rcases le_or_gt M n with hMn | hMn
  · exact ⟨TauCeti.stabilizeGL R hMn u, TauCeti.AlgebraicK1.mk_stabilizeGL hMn u⟩
  · obtain ⟨g, e, he, rfl⟩ := exists_glStabilizeLe_mul_elementary hn hMn.le u
    have he1 : TauCeti.AlgebraicK1.mk R M e = 1 := TauCeti.AlgebraicK1.mk_eq_one_iff.mpr
      ⟨M, le_rfl, by rwa [TauCeti.stabilizeGL_refl, MonoidHom.id_apply]⟩
    refine ⟨g, ?_⟩
    rw [map_mul, he1, mul_one]
    exact (TauCeti.AlgebraicK1.mk_stabilizeGL hMn.le g).symm
/-- Over `R` with `Ring.HasStableRange 2 R`, `abToK1 n R` is surjective for `n ≥ 2`. -/
theorem abToK1_surjective_of_hasStableRange_two {R : Type u} [CommRing R]
    [Ring.HasStableRange 2 R] {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (abToK1 n R) := fun x ↦ by
  obtain ⟨y, rfl⟩ : ∃ y, Group.Abelianization.of y = x := ⟨Quotient.out x, Quotient.out_eq x⟩
  obtain ⟨M, u, rfl⟩ := TauCeti.StableGeneralLinearGroup.exists_of y
  rcases le_or_gt M n with hMn | hMn
  · refine ⟨Group.Abelianization.of (glStabilizeLe hMn R u), ?_⟩
    change Group.Abelianization.map (glToStable n R) (Group.Abelianization.of (TauCeti.stabilizeGL
      R hMn u)) =
      Group.Abelianization.of (TauCeti.StableGeneralLinearGroup.of R M u)
    rw [Group.Abelianization.map_of]
    exact congrArg Group.Abelianization.of (TauCeti.StableGeneralLinearGroup.of_stabilizeGL hMn u)
  · obtain ⟨g, e, he, rfl⟩ := exists_glStabilizeLe_mul_elementary hn hMn.le u
    have he1 : Group.Abelianization.of (TauCeti.StableGeneralLinearGroup.of R M e) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr
        (TauCeti.StableGeneralLinearGroup.elementarySubgroup_eq_commutator (A := R) ▸
          TauCeti.StableGeneralLinearGroup.of_mem_elementarySubgroup he)
    refine ⟨Group.Abelianization.of g, ?_⟩
    change Group.Abelianization.map (glToStable n R) (Group.Abelianization.of g) =
      Group.Abelianization.of (TauCeti.StableGeneralLinearGroup.of R M
        (TauCeti.stabilizeGL R hMn.le g * e))
    rw [Group.Abelianization.map_of, map_mul, map_mul, he1, mul_one]
    exact congrArg Group.Abelianization.of (TauCeti.StableGeneralLinearGroup.of_stabilizeGL hMn.le
      g).symm
/-- Over `R` with `HasStableRange 2`, `PaperLib.Algebra.KTheory.SpecialK1.mkSL n` is surjective
for `n ≥ 2`. -/
theorem mkSL_specialK1_surjective_of_hasStableRange_two {R : Type u} [CommRing R]
    [Ring.HasStableRange 2 R] {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (PaperLib.Algebra.KTheory.SpecialK1.mkSL (R := R) n) := fun x ↦ by
  obtain ⟨g, hg⟩ := mk_algebraicK1_surjective_of_hasStableRange_two hn x.1
  have hdet : Matrix.GeneralLinearGroup.det g = 1 := by
    rw [← PaperLib.Algebra.KTheory.AlgebraicK1.det_mk n g, hg]
    exact PaperLib.Algebra.KTheory.mem_specialK1_iff.mp x.2
  have hdet_mat : (g : Matrix (Fin n) (Fin n) R).det = 1 := by
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using congrArg Units.val hdet
  let s : Matrix.SpecialLinearGroup (Fin n) R := ⟨(g : Matrix (Fin n) (Fin n) R), hdet_mat⟩
  refine ⟨s, Subtype.ext ?_⟩
  rw [PaperLib.Algebra.KTheory.SpecialK1.coe_mkSL, show s.toGL = g from Units.ext rfl, hg]
/-- Degree-one homology surjectivity (`n ≥ 2`) when `Ring.HasStableRange 2 R`. -/
theorem glHomologyStabilize_one_surjective_of_hasStableRange_two (k : Type u) [CommRing k]
    {R : Type u} [CommRing R] [Ring.HasStableRange 2 R] {n : ℕ} (hn : 2 ≤ n) (A : Type u)
    [AddCommGroup A] [Module k A] : Function.Surjective (glHomologyStabilize k n R A 1) :=
  homology_one_surjective_of_ab_surjective k (abStabilize_surjective_of_hasStableRange_two hn) A
/-- Specialization of degree-one homology surjectivity (`n ≥ 2`) to any Dedekind ring `R`. -/
theorem glHomologyStabilize_one_surjective_of_isDedekindRing (k : Type u) [CommRing k]
    (R : Type u) [CommRing R] [IsDedekindRing R] {n : ℕ} (hn : 2 ≤ n) (A : Type u)
    [AddCommGroup A] [Module k A] : Function.Surjective (glHomologyStabilize k n R A 1) := by
  have hsr : Ring.HasStableRange 2 R := hasStableRange_two_of_isDedekindRing R
  exact glHomologyStabilize_one_surjective_of_hasStableRange_two k hn A
/-- Specialization of degree-one homology surjectivity (`n ≥ 2`) to `Localization.Away ℓ`. -/
theorem glHomologyStabilize_one_surjective_localizationAway (k : Type u) [CommRing k]
    {R : Type u} [CommRing R] [IsDedekindRing R] (ℓ : R) {n : ℕ} (hn : 2 ≤ n) (A : Type u)
    [AddCommGroup A] [Module k A] :
    Function.Surjective (glHomologyStabilize k n (Localization.Away ℓ) A 1) := by
  have hsr : Ring.HasStableRange 2 (Localization.Away ℓ) := hasStableRange_two_localizationAway ℓ
  exact glHomologyStabilize_one_surjective_of_hasStableRange_two k hn A
/-- Over a commutative `GE₂`-ring with `HasStableRange 2`, `g ∈ Eₙ(R) ↔ g.det = 1` (`n ≥ 1`). -/
theorem mem_elementarySubgroup_iff_det_eq_one_of_isGE2Ring {R : Type*} [CommRing R]
    [Ring.HasStableRange 2 R] [Ring.IsGE2Ring R] {n : ℕ} (hn : 1 ≤ n) (g : GL (Fin n) R) :
    g ∈ TauCeti.elementarySubgroup (Fin n) R ↔ Matrix.GeneralLinearGroup.det g = 1 := by
  refine ⟨det_eq_one_of_mem_elementary, fun hdet ↦ ?_⟩
  by_cases hn1 : n = 1
  · subst hn1
    have hg1 : g = 1 := Units.ext (Matrix.ext fun i j ↦ by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one] using
        congrArg Units.val hdet)
    exact hg1 ▸ one_mem _
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨g₀, e, he, rfl⟩ := exists_glStabilizeLe_mul_elementary (le_refl 2) hn2 g
    have hdet0 : (g₀ : Matrix (Fin 2) (Fin 2) R).det = 1 := by
      rw [map_mul, det_glStabilizeLe, det_eq_one_of_mem_elementary he, mul_one] at hdet
      simpa [Matrix.GeneralLinearGroup.val_det_apply] using congrArg Units.val hdet
    let s : Matrix.SpecialLinearGroup (Fin 2) R := ⟨(g₀ : Matrix (Fin 2) (Fin 2) R), hdet0⟩
    have hg₀ : g₀ ∈ TauCeti.elementarySubgroup (Fin 2) R :=
      (show s.toGL = g₀ from Units.ext rfl) ▸ Ring.IsGE2Ring.mem_elementarySubgroup s
    exact mul_mem (TauCeti.map_stabilizeGL_elementarySubgroup_le hn2 ⟨g₀, hg₀, rfl⟩) he
/-- Commutator perfection `commutator (GLₙ(R)) = Eₙ(R)` for `n ≥ 3` over `GE₂` + `sr ≤ 2` rings. -/
theorem commutator_gl_eq_elementarySubgroup_of_three_le {R : Type*} [CommRing R]
    [Ring.HasStableRange 2 R] [Ring.IsGE2Ring R] {n : ℕ} (hn : 3 ≤ n) :
    commutator (GL (Fin n) R) = TauCeti.elementarySubgroup (Fin n) R := by
  have hcard : 3 ≤ Fintype.card (Fin n) := by simpa using hn
  refine le_antisymm (Subgroup.commutator_le.mpr fun _ _ _ _ ↦ ?_)
    (TauCeti.elementarySubgroup_le_commutator hcard)
  rw [mem_elementarySubgroup_iff_det_eq_one_of_isGE2Ring (by omega), map_commutatorElement]
  exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)
/-- Determinant abelianization isomorphism `GLₙ(R)ᵃᵇ ≃* Rˣ` for `n ≥ 3`. -/
noncomputable def abDetEquiv {R : Type u} [CommRing R] [Ring.HasStableRange 2 R]
    [Ring.IsGE2Ring R] (n : ℕ) (hn : 3 ≤ n) : Group.Abelianization (GL (Fin n) R) ≃* Rˣ :=
  MonoidHom.toMulEquiv (abDet n R) (unitsToAb n (by omega) R)
    (Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun g ↦ by
      have hcomm : g * (unitsToGL n (by omega) R (Matrix.GeneralLinearGroup.det g))⁻¹ ∈
          commutator (GL (Fin n) R) := by
        rw [commutator_gl_eq_elementarySubgroup_of_three_le hn,
          mem_elementarySubgroup_iff_det_eq_one_of_isGE2Ring (by omega), map_mul, map_inv,
          det_unitsToGL, mul_inv_cancel]
      have heq1 : Group.Abelianization.of
          (g * (unitsToGL n (by omega) R (Matrix.GeneralLinearGroup.det g))⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hcomm
      rw [map_mul, map_inv, mul_inv_eq_one] at heq1
      exact heq1.symm))
    (abDet_comp_unitsToAb n (by omega) R)
/-- Bijective `Abelianization` stability (`n ≥ 3`) over commutative `GE₂` + `sr ≤ 2` rings. -/
theorem abStabilize_bijective_of_three_le {R : Type u} [CommRing R] [Ring.HasStableRange 2 R]
    [Ring.IsGE2Ring R] {n : ℕ} (hn : 3 ≤ n) : Function.Bijective (abStabilize n R) := by
  have hcomm : (abDet (n + 1) R).comp (abStabilize n R) = abDet n R :=
    Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun g ↦ by
      change Group.Abelianization.lift Matrix.GeneralLinearGroup.det
        (Group.Abelianization.of (glStabilizeLe (Nat.le_succ n) R g)) =
          Matrix.GeneralLinearGroup.det g
      rw [Group.Abelianization.lift_apply_of, det_glStabilizeLe])
  have hinj : Function.Injective (abDet (n + 1) R ∘ abStabilize n R) :=
    MonoidHom.coe_comp (abDet (n + 1) R) (abStabilize n R) ▸ hcomm ▸ (abDetEquiv n hn).injective
  exact ⟨hinj.of_comp, abStabilize_surjective_of_hasStableRange_two (by omega)⟩
/-- Stabilization `abToK1 n R` is bijective for `n ≥ 3` over commutative `GE₂` + `sr ≤ 2` rings. -/
theorem abToK1_bijective_of_three_le {R : Type u} [CommRing R] [Ring.HasStableRange 2 R]
    [Ring.IsGE2Ring R] {n : ℕ} (hn : 3 ≤ n) : Function.Bijective (abToK1 n R) := by
  let detK1 : TauCeti.AlgebraicK1 R →* Rˣ :=
    Group.Abelianization.lift (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det R)
  have hcomm : detK1.comp (abToK1 n R) = abDet n R :=
    Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun g ↦ by
      change detK1 (Group.Abelianization.map (glToStable n R) (Group.Abelianization.of g)) =
        Group.Abelianization.lift Matrix.GeneralLinearGroup.det (Group.Abelianization.of g)
      rw [Group.Abelianization.map_of, Group.Abelianization.lift_apply_of,
        Group.Abelianization.lift_apply_of]
      exact PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det_of n g)
  have hinj : Function.Injective (detK1 ∘ abToK1 n R) :=
    MonoidHom.coe_comp detK1 (abToK1 n R) ▸ hcomm ▸ (abDetEquiv n hn).injective
  exact ⟨hinj.of_comp, abToK1_surjective_of_hasStableRange_two (by omega)⟩
private lemma isIso_moduleCat_of_bijective {k : Type u} [CommRing k] {X Y : ModuleCat.{u} k}
    (f : X ⟶ Y) (hf : Function.Bijective f) : IsIso f := by
  have hmono : Mono f := (ModuleCat.mono_iff_injective f).mpr hf.1
  have hepi : Epi f := (ModuleCat.epi_iff_surjective f).mpr hf.2
  exact isIso_of_mono_of_epi f
/-- Multi-step stabilization `glHomologyStabilizeLe` is an isomorphism above threshold `n₀`. -/
theorem isIso_glHomologyStabilizeLe_of_step_isIso {k : Type u} [CommRing k] {R : Type u} [Ring R]
    {A : Type u} [AddCommGroup A] [Module k A] {m n₀ : ℕ}
    (hIso : ∀ n : ℕ, n₀ ≤ n → IsIso (glHomologyStabilize k n R A m)) {N : ℕ} (hN : n₀ ≤ N) :
    IsIso (glHomologyStabilizeLe k hN R A m) := by
  obtain ⟨d, rfl⟩ : ∃ d, N = n₀ + d := ⟨N - n₀, by omega⟩
  induction d with
  | zero =>
    rw [glHomologyStabilizeLe_refl]
    infer_instance
  | succ d ih =>
    rw [(glHomologyStabilizeLe_trans k (Nat.le_add_right n₀ d) (Nat.le_succ (n₀ + d)) R A m).symm]
    have h1 : IsIso (glHomologyStabilizeLe k (Nat.le_add_right n₀ d) R A m) :=
      ih (Nat.le_add_right n₀ d)
    have h2 : IsIso (glHomologyStabilizeLe k (Nat.le_succ (n₀ + d)) R A m) :=
      hIso (n₀ + d) (by omega)
    infer_instance
/-- Degree-one homology isomorphism stability (`n ≥ 3 = 2·1 + 1`) over `GE₂` + `sr ≤ 2` rings. -/
theorem isIso_glHomologyStabilize_one_of_three_le (k : Type u) [CommRing k] {R : Type u}
    [CommRing R] [Ring.HasStableRange 2 R] [Ring.IsGE2Ring R] {n : ℕ} (hn : 3 ≤ n) (A : Type u)
    [AddCommGroup A] [Module k A] : IsIso (glHomologyStabilize k n R A 1) :=
  isIso_moduleCat_of_bijective _
    (homology_one_bijective_of_ab_bijective k (abStabilize_bijective_of_three_le hn) A)
/-- Multi-step degree-one `glHomologyStabilizeLe` is an isomorphism for `3 ≤ n ≤ N`. -/
theorem isIso_glHomologyStabilizeLe_one_of_three_le (k : Type u) [CommRing k] {R : Type u}
    [CommRing R] [Ring.HasStableRange 2 R] [Ring.IsGE2Ring R] {n N : ℕ} (hn : 3 ≤ n) (h : n ≤ N)
    (A : Type u) [AddCommGroup A] [Module k A] : IsIso (glHomologyStabilizeLe k h R A 1) :=
  isIso_glHomologyStabilizeLe_of_step_isIso
    (fun _ hm ↦ isIso_glHomologyStabilize_one_of_three_le k (hn.trans hm) A) h
/-- Colimit degree-one homology stabilization `glHomologyToStable` is an isomorphism (`n ≥ 3`). -/
theorem isIso_glHomologyToStable_one_of_three_le (k : Type u) [CommRing k] {R : Type u}
    [CommRing R] [Ring.HasStableRange 2 R] [Ring.IsGE2Ring R] {n : ℕ} (hn : 3 ≤ n) (A : Type u)
    [AddCommGroup A] [Module k A] : IsIso (glHomologyToStable k n R A 1) :=
  isIso_moduleCat_of_bijective _
    (homology_one_bijective_of_ab_bijective k (abToK1_bijective_of_three_le hn) A)
/-- Away-localization specialization: `glHomologyStabilize` is an `H₁` isomorphism (`n ≥ 3`). -/
theorem isIso_glHomologyStabilize_one_localizationAway_of_three_le (k : Type u) [CommRing k]
    {D : Type u} [EuclideanDomain D] (ℓ : D) {n : ℕ} (hn : 3 ≤ n) (A : Type u) [AddCommGroup A]
    [Module k A] : IsIso (glHomologyStabilize k n (Localization.Away ℓ) A 1) := by
  have hsr : Ring.HasStableRange 2 (Localization.Away ℓ) := hasStableRange_two_localizationAway ℓ
  have hge2 := isGE2Ring_localizationAway_of_euclideanDomain ℓ
  exact isIso_glHomologyStabilize_one_of_three_le k hn A

/-! ## 4. Stable-range threshold calculus and finite-rank Chern receiver reduction -/

/-- The van der Kallen homology stability threshold `2 * m + sr - 1` (in `ℕ`). -/
@[expose] def vanDerKallenThreshold (sr m : ℕ) : ℕ := 2 * m + sr - 1
/-- The Dedekind stability threshold `2 * m + 1` in homological degree `m` (`sr ≤ 2`). -/
@[expose] def dedekindStabilityBound (m : ℕ) : ℕ := 2 * m + 1
/-- At stable rank `sr = 2`, `vanDerKallenThreshold 2 m = dedekindStabilityBound m`. -/
@[scoped simp]
theorem vanDerKallenThreshold_two (m : ℕ) :
    vanDerKallenThreshold 2 m = dedekindStabilityBound m := by
  change 2 * m + 2 - 1 = 2 * m + 1
  omega
/-- Step compatibility defect `Φ ↦ glHomologyStabilize n ≫ Φ (n + 1) - Φ n`. -/
noncomputable def stableHomologyStepDefect (k : Type u) [CommRing k] (R : Type u) [Ring R]
    (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) (C : ModuleCat.{u} k) (n : ℕ) :
    (∀ i : ℕ, groupHomology (trivialGLRep k i R A) m ⟶ C) →ₗ[k]
      (groupHomology (trivialGLRep k n R A) m ⟶ C) where
  toFun Φ := glHomologyStabilize k n R A m ≫ Φ (n + 1) - Φ n
  map_add' Φ Ψ := by
    simp only [Pi.add_apply, Preadditive.comp_add]
    abel
  map_smul' c Φ := by
    simp only [Pi.smul_apply, Linear.comp_smul, RingHom.id_apply, smul_sub]
/-- `k`-submodule of compatible homology receivers out of `{Hₘ(GLₙ(R), A)}_{n ∈ ℕ}` into `C`. -/
noncomputable def stableHomologyHomSubmodule (k : Type u) [CommRing k] (R : Type u) [Ring R]
    (A : Type u) [AddCommGroup A] [Module k A] (m : ℕ) (C : ModuleCat.{u} k) :
    Submodule k (∀ n : ℕ, groupHomology (trivialGLRep k n R A) m ⟶ C) :=
  ⨅ n : ℕ, LinearMap.ker (stableHomologyStepDefect k R A m C n)
/-- Compatible `k`-linear receiver out of `{Hₘ(GLₙ(R), A)}_{n ∈ ℕ}` into `C : ModuleCat k`. -/
abbrev StableHomologyHom (k : Type u) [CommRing k] (R : Type u) [Ring R] (A : Type u)
    [AddCommGroup A] [Module k A] (m : ℕ) (C : ModuleCat.{u} k) : Type u :=
  stableHomologyHomSubmodule k R A m C
namespace StableHomologyHom
/-- Rank-`n` receiver morphism `Hₘ(GLₙ(R), A) ⟶ C` of `Φ : StableHomologyHom`. -/
def component {k : Type u} [CommRing k] {R : Type u} [Ring R] {A : Type u} [AddCommGroup A]
    [Module k A] {m : ℕ} {C : ModuleCat.{u} k} (Φ : StableHomologyHom k R A m C) (n : ℕ) :
    groupHomology (trivialGLRep k n R A) m ⟶ C :=
  Φ.1 n
/-- Compatibility of `Φ : StableHomologyHom` with one-step `glHomologyStabilize`. -/
theorem stabilize_comp {k : Type u} [CommRing k] {R : Type u} [Ring R] {A : Type u}
    [AddCommGroup A] [Module k A] {m : ℕ} {C : ModuleCat.{u} k}
    (Φ : StableHomologyHom k R A m C) (n : ℕ) :
    glHomologyStabilize k n R A m ≫ Φ.component (n + 1) = Φ.component n := by
  have hmem : Φ.1 ∈ LinearMap.ker (stableHomologyStepDefect k R A m C n) :=
    (Submodule.mem_iInf _).mp Φ.2 n
  exact sub_eq_zero.mp hmem
/-- Pullback of a stable homology receiver `ψ : Hₘ(GL(R), A) ⟶ C` to `StableHomologyHom`. -/
noncomputable def ofStableHom {k : Type u} [CommRing k] {R : Type u} [Ring R] {A : Type u}
    [AddCommGroup A] [Module k A] {m : ℕ} {C : ModuleCat.{u} k}
    (ψ : groupHomology (trivialStableGLRep k R A) m ⟶ C) : StableHomologyHom k R A m C :=
  ⟨fun n ↦ glHomologyToStable k n R A m ≫ ψ, (Submodule.mem_iInf _).mpr fun n ↦
    sub_eq_zero.mpr (by rw [← Category.assoc, glHomologyStabilize_comp_toStable])⟩
/-- Compatibility of `Φ : StableHomologyHom` with multi-step `glHomologyStabilizeLe`. -/
theorem stabilizeLe_comp {k : Type u} [CommRing k] {R : Type u} [Ring R] {A : Type u}
    [AddCommGroup A] [Module k A] {m : ℕ} {C : ModuleCat.{u} k}
    (Φ : StableHomologyHom k R A m C) {n N : ℕ} (h : n ≤ N) :
    glHomologyStabilizeLe k h R A m ≫ Φ.component N = Φ.component n := by
  obtain ⟨d, rfl⟩ : ∃ d, N = n + d := ⟨N - n, by omega⟩
  induction d with
  | zero =>
    rw [glHomologyStabilizeLe_refl, Category.id_comp]
    rfl
  | succ d ih =>
    rw [(glHomologyStabilizeLe_trans k (Nat.le_add_right n d) (Nat.le_succ (n + d)) R A m).symm,
      Category.assoc]
    change glHomologyStabilizeLe k (Nat.le_add_right n d) R A m ≫
      (glHomologyStabilize k (n + d) R A m ≫ Φ.component ((n + d) + 1)) = Φ.component n
    rw [Φ.stabilize_comp]
    exact ih (Nat.le_add_right n d)
/-- Compatible receivers `Φ, Ψ` agree everywhere as soon as they agree at stability rank `n₀`. -/
theorem eq_of_component_eq_of_isIso {k : Type u} [CommRing k] {R : Type u} [Ring R] {A : Type u}
    [AddCommGroup A] [Module k A] {m n₀ : ℕ} {C : ModuleCat.{u} k}
    (hIso : ∀ n : ℕ, n₀ ≤ n → IsIso (glHomologyStabilize k n R A m))
    {Φ Ψ : StableHomologyHom k R A m C} (h₀ : Φ.component n₀ = Ψ.component n₀) : Φ = Ψ := by
  refine Subtype.ext (funext fun n ↦ ?_)
  change Φ.component n = Ψ.component n
  rcases le_or_gt n n₀ with hle | hgt
  · rw [← Φ.stabilizeLe_comp hle, ← Ψ.stabilizeLe_comp hle, h₀]
  · have hIsoLe := isIso_glHomologyStabilizeLe_of_step_isIso hIso hgt.le
    rw [← cancel_epi (glHomologyStabilizeLe k hgt.le R A m), Φ.stabilizeLe_comp hgt.le,
      Ψ.stabilizeLe_comp hgt.le, h₀]
private lemma inv_stabilizeLe_refl {k : Type u} [CommRing k] {R : Type u} [Ring R] {A : Type u}
    [AddCommGroup A] [Module k A] {m n₀ : ℕ}
    [IsIso (glHomologyStabilizeLe k (le_refl n₀) R A m)] :
    inv (glHomologyStabilizeLe k (le_refl n₀) R A m) = 𝟙 _ := by
  rw [← cancel_epi (glHomologyStabilizeLe k (le_refl n₀) R A m), IsIso.hom_inv_id,
    glHomologyStabilizeLe_refl, Category.comp_id]
/-- Finite-rank receiver equivalence at stability threshold `n₀`. -/
noncomputable def equivThresholdHom {k : Type u} [CommRing k] {R : Type u} [Ring R] {A : Type u}
    [AddCommGroup A] [Module k A] {m : ℕ} (n₀ : ℕ) (C : ModuleCat.{u} k)
    (hIso : ∀ n : ℕ, n₀ ≤ n → IsIso (glHomologyStabilize k n R A m)) :
    StableHomologyHom k R A m C ≃ₗ[k] (groupHomology (trivialGLRep k n₀ R A) m ⟶ C) where
  toFun Φ := Φ.component n₀
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ₀ :=
    ⟨fun n ↦
        if h : n < n₀ then glHomologyStabilizeLe k h.le R A m ≫ φ₀
        else
          have hIsoLe := isIso_glHomologyStabilizeLe_of_step_isIso hIso (not_lt.mp h)
          inv (glHomologyStabilizeLe k (not_lt.mp h) R A m) ≫ φ₀,
      (Submodule.mem_iInf _).mpr fun n ↦ sub_eq_zero.mpr (by
        dsimp only
        by_cases hn1 : n + 1 < n₀
        · have hn : n < n₀ := by omega
          simp only [hn1, hn, ↓reduceDIte, ← Category.assoc]
          change (glHomologyStabilizeLe k (Nat.le_succ n) R A m ≫
            glHomologyStabilizeLe k hn1.le R A m) ≫ φ₀ = _
          rw [glHomologyStabilizeLe_trans]
        · simp only [hn1, ↓reduceDIte]
          by_cases hn : n < n₀
          · obtain rfl : n + 1 = n₀ := by omega
            have hIsoId := isIso_glHomologyStabilizeLe_of_step_isIso hIso (le_refl (n + 1))
            simp only [hn, ↓reduceDIte, inv_stabilizeLe_refl, Category.id_comp]
            rfl
          · simp only [hn, ↓reduceDIte, ← Category.assoc]
            have hIsoN := isIso_glHomologyStabilizeLe_of_step_isIso hIso (not_lt.mp hn)
            have hIsoN1 := isIso_glHomologyStabilizeLe_of_step_isIso hIso (not_lt.mp hn1)
            congr 1
            rw [← cancel_mono (glHomologyStabilizeLe k (not_lt.mp hn1) R A m), Category.assoc,
              IsIso.inv_hom_id, Category.comp_id,
              (glHomologyStabilizeLe_trans k (not_lt.mp hn) (Nat.le_succ n) R A m).symm,
              ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
            rfl)⟩
  left_inv Φ := eq_of_component_eq_of_isIso hIso (by
    have hIsoId := isIso_glHomologyStabilizeLe_of_step_isIso hIso (le_refl n₀)
    change (if h : n₀ < n₀ then _ else _) = Φ.component n₀
    simp only [lt_irrefl n₀, ↓reduceDIte, inv_stabilizeLe_refl, Category.id_comp])
  right_inv φ₀ := by
    have hIsoId := isIso_glHomologyStabilizeLe_of_step_isIso hIso (le_refl n₀)
    dsimp only [component]
    simp only [lt_irrefl n₀, ↓reduceDIte, inv_stabilizeLe_refl, Category.id_comp]
/-- Dedekind-bound (`n = 2m + 1`) finite-rank receiver reduction. -/
noncomputable def equivDedekindBoundHom {k : Type u} [CommRing k] {R : Type u} [Ring R]
    {A : Type u} [AddCommGroup A] [Module k A] (m : ℕ) (C : ModuleCat.{u} k)
    (hIso : ∀ n : ℕ, dedekindStabilityBound m ≤ n → IsIso (glHomologyStabilize k n R A m)) :
    StableHomologyHom k R A m C ≃ₗ[k]
      (groupHomology (trivialGLRep k (dedekindStabilityBound m) R A) m ⟶ C) :=
  equivThresholdHom (dedekindStabilityBound m) C hIso
end StableHomologyHom
/-- Stable receiver factorization through finite rank `2m + 1`. -/
noncomputable def stableReceiverEquivDedekindBoundHom {k : Type u} [CommRing k] {R : Type u}
    [Ring R] {A : Type u} [AddCommGroup A] [Module k A] (m : ℕ) (C : ModuleCat.{u} k)
    (hIso : IsIso (glHomologyToStable k (dedekindStabilityBound m) R A m)) :
    (groupHomology (trivialStableGLRep k R A) m ⟶ C) ≃ₗ[k]
      (groupHomology (trivialGLRep k (dedekindStabilityBound m) R A) m ⟶ C) where
  toFun ψ := glHomologyToStable k (dedekindStabilityBound m) R A m ≫ ψ
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  invFun φ := inv (glHomologyToStable k (dedekindStabilityBound m) R A m) ≫ φ
  left_inv _ := by
    dsimp only
    rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  right_inv _ := by
    dsimp only
    rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
/-- Unconditional degree-zero tower receiver equivalence with rank `2·0 + 1 = 1`. -/
noncomputable def stableHomologyHomZeroEquiv (k : Type u) [CommRing k] (R : Type u) [Ring R]
    (A : Type u) [AddCommGroup A] [Module k A] (C : ModuleCat.{u} k) :
    StableHomologyHom k R A 0 C ≃ₗ[k] (groupHomology (trivialGLRep k 1 R A) 0 ⟶ C) :=
  StableHomologyHom.equivDedekindBoundHom 0 C fun n _ ↦ isIso_glHomologyStabilize_zero k n R A
/-- Unconditional degree-zero stable receiver equivalence with rank `2·0 + 1 = 1`. -/
noncomputable def stableReceiverZeroEquiv (k : Type u) [CommRing k] (R : Type u) [Ring R]
    (A : Type u) [AddCommGroup A] [Module k A] (C : ModuleCat.{u} k) :
    (groupHomology (trivialStableGLRep k R A) 0 ⟶ C) ≃ₗ[k]
      (groupHomology (trivialGLRep k 1 R A) 0 ⟶ C) :=
  stableReceiverEquivDedekindBoundHom 0 C (isIso_glHomologyToStable_zero k 1 R A)
/-- Unconditional degree-one tower receiver equivalence with rank `2·1 + 1 = 3`. -/
noncomputable def stableHomologyHomOneEquiv (k : Type u) [CommRing k] (R : Type u) [CommRing R]
    [Ring.HasStableRange 2 R] [Ring.IsGE2Ring R] (A : Type u) [AddCommGroup A] [Module k A]
    (C : ModuleCat.{u} k) :
    StableHomologyHom k R A 1 C ≃ₗ[k] (groupHomology (trivialGLRep k 3 R A) 1 ⟶ C) :=
  StableHomologyHom.equivDedekindBoundHom 1 C fun _ hn ↦
    isIso_glHomologyStabilize_one_of_three_le k hn A
/-- Unconditional degree-one stable receiver equivalence with rank `2·1 + 1 = 3`. -/
noncomputable def stableReceiverOneEquiv (k : Type u) [CommRing k] (R : Type u) [CommRing R]
    [Ring.HasStableRange 2 R] [Ring.IsGE2Ring R] (A : Type u) [AddCommGroup A] [Module k A]
    (C : ModuleCat.{u} k) :
    (groupHomology (trivialStableGLRep k R A) 1 ⟶ C) ≃ₗ[k]
      (groupHomology (trivialGLRep k 3 R A) 1 ⟶ C) :=
  stableReceiverEquivDedekindBoundHom 1 C (isIso_glHomologyToStable_one_of_three_le k (le_refl 3) A)
/-- Stabilized determinant homomorphism `H₁(GL(R), ℤ) ⟶ Additive Rˣ` in `ModuleCat ℤ`. -/
noncomputable def stableDetHomologyMap (R : Type) [CommRing R] :
    groupHomology (trivialStableGLRep ℤ R ℤ) 1 ⟶ ModuleCat.of ℤ (Additive Rˣ) :=
  (fun (X : ModuleCat ℤ) (f : X →+ Additive Rˣ) ↦
    ModuleCat.ofHom ⟨⟨f, f.map_add'⟩, fun c x ↦ Int.induction_on c
      (by
        rw [RingHom.id_apply, X.isModule.zero_smul]
        simp)
      (fun _ hi ↦ by
        simp only [RingHom.id_apply] at hi ⊢
        rw [X.isModule.add_smul, X.isModule.one_smul, map_add, hi, add_smul, one_smul])
      (fun i hi ↦ by
        simp only [RingHom.id_apply] at hi ⊢
        have h1 := congrArg f (X.isModule.add_smul (-↑i - 1) 1 x)
        rw [show (-↑i - 1 + 1 : ℤ) = -↑i by omega, X.isModule.one_smul, map_add, hi] at h1
        rw [eq_sub_of_add_eq h1.symm, sub_smul, one_smul])⟩)
    (groupHomology (trivialStableGLRep ℤ R ℤ) 1) <|
    (Group.Abelianization.lift
      (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det R)).toAdditive.comp <|
      (AlgebraTensorModule.rid ℤ ℤ (Additive (TauCeti.AlgebraicK1 R))).toAddEquiv.toAddMonoidHom
        |>.comp (groupHomology.H1AddEquivOfIsTrivial (trivialStableGLRep ℤ R ℤ)).toAddMonoidHom
/-- Concrete ground producer 1 of `StableHomologyHom` over `R = ℤ`. -/
noncomputable def intDetHomologyHom :
    StableHomologyHom ℤ ℤ ℤ 1 (ModuleCat.of ℤ (Additive ℤˣ)) :=
  StableHomologyHom.ofStableHom (stableDetHomologyMap ℤ)
/-- Concrete ground producer 2 of `StableHomologyHom` over `R = Localization.Away (2 : ℤ)`. -/
noncomputable def dyadicDetHomologyHom :
    StableHomologyHom ℤ (Localization.Away (2 : ℤ)) ℤ 1
      (ModuleCat.of ℤ (Additive (Localization.Away (2 : ℤ))ˣ)) :=
  StableHomologyHom.ofStableHom (stableDetHomologyMap (Localization.Away (2 : ℤ)))
/-! ## 5. Concrete arithmetic instantiations and sharpness counterexamples -/
/-- Concrete Dedekind/stable-rank-two/GE₂ verification across `ℤ`, `ℤ[1/2]`, and `GaussianInt`. -/
theorem hasStableRange_two_int_dyadic_gaussian :
    IsDedekindDomain (Localization.Away (2 : ℤ)) ∧ Ring.HasStableRange 2 ℤ ∧
    Ring.HasStableRange 2 (Localization.Away (2 : ℤ)) ∧ Ring.HasStableRange 2 GaussianInt ∧
    Ring.IsGE2Ring (Localization.Away (2 : ℤ)) ∧ Ring.IsGE2Ring GaussianInt :=
  ⟨isDedekindDomain_localizationAway (by decide : (2 : ℤ) ≠ 0),
    hasStableRange_two_of_isDedekindDomain ℤ, hasStableRange_two_localizationAway (2 : ℤ),
    hasStableRange_two_of_isDedekindDomain GaussianInt,
    isGE2Ring_localizationAway_of_euclideanDomain (2 : ℤ), inferInstance⟩
/-- Concrete degree-one homology stability isomorphism `H₁(GL₃(ℤ), ℤ) ≅ H₁(GL₄(ℤ), ℤ)`. -/
theorem isIso_glHomologyStabilize_one_int_three : IsIso (glHomologyStabilize ℤ 3 ℤ ℤ 1) :=
  isIso_glHomologyStabilize_one_of_three_le ℤ (le_refl 3) ℤ
/-- Concrete degree-one homology stability isomorphism `H₁(GL₃(ℤ[1/2]), ℤ) ≅ H₁(GL₄(ℤ[1/2]), ℤ)`. -/
theorem isIso_glHomologyStabilize_one_dyadic_three :
    IsIso (glHomologyStabilize ℤ 3 (Localization.Away (2 : ℤ)) ℤ 1) :=
  isIso_glHomologyStabilize_one_localizationAway_of_three_le ℤ (2 : ℤ) (le_refl 3) ℤ
/-- Concrete degree-one homology stability isomorphism `H₁(GL₃(ℤ[i]), ℤ) ≅ H₁(GL₄(ℤ[i]), ℤ)`. -/
theorem isIso_glHomologyStabilize_one_gaussianInt_three :
    IsIso (glHomologyStabilize ℤ 3 GaussianInt ℤ 1) :=
  isIso_glHomologyStabilize_one_of_three_le ℤ (le_refl 3) ℤ
private lemma stableDetHomologyMap_eval_unit (R : Type) [CommRing R] (n : ℕ) (hn : 1 ≤ n)
    (u : Rˣ) :
    (StableHomologyHom.ofStableHom (stableDetHomologyMap R)).component n
        ((groupHomology.H1AddEquivOfIsTrivial (trivialGLRep ℤ n R ℤ)).symm
          (Additive.ofMul (unitsToAb n hn R u) ⊗ₜ[ℤ] (1 : ℤ))) = Additive.ofMul u := by
  have hnat := h1AddEquiv_naturality ℤ (glToStable n R) ℤ
    (Additive.ofMul (unitsToAb n hn R u) ⊗ₜ[ℤ] (1 : ℤ))
  rw [show (StableHomologyHom.ofStableHom (stableDetHomologyMap R)).component n =
    glHomologyToStable ℤ n R ℤ 1 ≫ stableDetHomologyMap R from rfl, ModuleCat.comp_apply]
  change (Group.Abelianization.lift
    (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det R)).toAdditive
    ((AlgebraTensorModule.rid ℤ ℤ (Additive (TauCeti.AlgebraicK1 R)))
      (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ (TauCeti.StableGeneralLinearGroup R) ℤ)
        (groupHomology.map (glToStable n R) (trivialResHom ℤ (glToStable n R) ℤ) 1
          ((groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ (GL (Fin n) R) ℤ)).symm
            (Additive.ofMul (unitsToAb n hn R u) ⊗ₜ[ℤ] (1 : ℤ)))))) = Additive.ofMul u
  rw [hnat]
  change (Group.Abelianization.lift
    (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det R)).toAdditive
    ((AlgebraTensorModule.rid ℤ ℤ (Additive (TauCeti.AlgebraicK1 R)))
      (Additive.ofMul (Group.Abelianization.map (glToStable n R) (unitsToAb n hn R u)) ⊗ₜ[ℤ] 1)) = _
  rw [AlgebraTensorModule.rid_tmul, one_smul]
  change Additive.ofMul (Group.Abelianization.lift
    (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det R)
    (Group.Abelianization.map (glToStable n R) (Group.Abelianization.of (unitsToGL n hn R u)))) = _
  rw [Group.Abelianization.map_of, Group.Abelianization.lift_apply_of]
  exact congrArg Additive.ofMul
    ((PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det_of n _).trans
      (det_unitsToGL n hn u))
/-- Non-degeneracy of `intDetHomologyHom` at rank `3` via `diag(-1, 1, 1) ∈ GL₃(ℤ)`. -/
theorem intDetHomologyHom_nontrivial :
    intDetHomologyHom.component 3 ≠ 0 ∧
      intDetHomologyHom.component 3
        ((groupHomology.H1AddEquivOfIsTrivial (trivialGLRep ℤ 3 ℤ ℤ)).symm
          (Additive.ofMul (unitsToAb 3 (by decide) ℤ (-1)) ⊗ₜ[ℤ] (1 : ℤ))) =
        Additive.ofMul (-1 : ℤˣ) := by
  have heval := stableDetHomologyMap_eval_unit ℤ 3 (by decide) (-1 : ℤˣ)
  refine ⟨fun hzero ↦ ?_, heval⟩
  have h0 : intDetHomologyHom.component 3
      ((groupHomology.H1AddEquivOfIsTrivial (trivialGLRep ℤ 3 ℤ ℤ)).symm
        (Additive.ofMul (unitsToAb 3 (by decide) ℤ (-1)) ⊗ₜ[ℤ] (1 : ℤ))) = 0 := by
    rw [hzero]
    rfl
  exact (by decide : (-1 : ℤˣ) ≠ 1) (Additive.ofMul.injective (heval.symm.trans h0))
/-- Non-degeneracy of `dyadicDetHomologyHom` at rank `3` via `2 ∈ (ℤ[1/2])ˣ`. -/
theorem dyadicDetHomologyHom_nontrivial : dyadicDetHomologyHom.component 3 ≠ 0 := fun hzero ↦ by
  let u₂ : (Localization.Away (2 : ℤ))ˣ := (IsLocalization.Away.algebraMap_isUnit (2 : ℤ)).unit
  have heval := stableDetHomologyMap_eval_unit (Localization.Away (2 : ℤ)) 3 (by decide) u₂
  have h0 : dyadicDetHomologyHom.component 3
      ((groupHomology.H1AddEquivOfIsTrivial (trivialGLRep ℤ 3 _ ℤ)).symm
        (Additive.ofMul (unitsToAb 3 (by decide) _ u₂) ⊗ₜ[ℤ] (1 : ℤ))) = 0 := by
    rw [hzero]
    rfl
  have halg : algebraMap ℤ (Localization.Away (2 : ℤ)) 2 =
      algebraMap ℤ (Localization.Away (2 : ℤ)) 1 := by
    simpa [u₂, IsUnit.unit_spec] using congrArg Units.val
      (Additive.ofMul.injective (heval.symm.trans h0))
  have hinj : Function.Injective (algebraMap ℤ (Localization.Away (2 : ℤ))) :=
    IsLocalization.injective (Localization.Away (2 : ℤ)) (M := Submonoid.powers (2 : ℤ)) (by
      rintro _ ⟨k, rfl⟩
      exact pow_mem (mem_nonZeroDivisors_of_ne_zero (by decide : (2 : ℤ) ≠ 0)) k)
  exact (by decide : (2 : ℤ) ≠ 1) (hinj halg)
private noncomputable def h1IntEquivAb (G : Type) [Group G] :
    groupHomology (Rep.trivial ℤ G ℤ) 1 ≃+ Additive (Group.Abelianization G) :=
  (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)).trans
    (AlgebraTensorModule.rid ℤ ℤ (Additive (Group.Abelianization G))).toAddEquiv
private lemma h1IntEquivAb_naturality {G H : Type} [Group G] [Group H] (f : G →* H)
    (x : groupHomology (Rep.trivial ℤ G ℤ) 1) :
    h1IntEquivAb H (groupHomology.map f (trivialResHom ℤ f ℤ) 1 x) =
      (Group.Abelianization.map f).toAdditive (h1IntEquivAb G x) := by
  obtain ⟨t, rfl⟩ := (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)).symm.surjective x
  dsimp only [h1IntEquivAb, AddEquiv.trans_apply]
  rw [AddEquiv.apply_symm_apply, h1AddEquiv_naturality]
  let lhs : Additive (Group.Abelianization G) ⊗[ℤ] ℤ →ₗ[ℤ] Additive (Group.Abelianization H) :=
    AddMonoidHom.toIntLinearMap <| (AlgebraTensorModule.rid ℤ ℤ _).toAddEquiv.toAddMonoidHom.comp
      (abTensorMap f ℤ).toAddMonoidHom
  let rhs : Additive (Group.Abelianization G) ⊗[ℤ] ℤ →ₗ[ℤ] Additive (Group.Abelianization H) :=
    AddMonoidHom.toIntLinearMap <| (Group.Abelianization.map f).toAdditive.comp
      (AlgebraTensorModule.rid ℤ ℤ _).toAddEquiv.toAddMonoidHom
  exact DFunLike.congr_fun (ext' fun z a ↦ (map_zsmul (Group.Abelianization.map f).toAdditive a
    z).symm :
    lhs = rhs) t
private lemma ab_surjective_of_h1Int_surjective {R : Type} [Ring R] {n : ℕ}
    (hsurj : Function.Surjective (glHomologyStabilize ℤ n R ℤ 1)) :
    Function.Surjective (abStabilize n R) := fun y ↦ by
  obtain ⟨x, hx⟩ := hsurj ((h1IntEquivAb (GL (Fin (n + 1)) R)).symm (Additive.ofMul y))
  refine ⟨Additive.toMul (h1IntEquivAb (GL (Fin n) R) x), ?_⟩
  have hnat := h1IntEquivAb_naturality (glStabilize n R) x
  change h1IntEquivAb _ (glHomologyStabilize ℤ n R ℤ 1 x) = _ at hnat
  rw [hx, AddEquiv.apply_symm_apply] at hnat
  exact Additive.ofMul.injective hnat.symm
private lemma ab_injective_of_h1Int_injective {R : Type} [Ring R] {n : ℕ}
    (hinj : Function.Injective (glHomologyStabilize ℤ n R ℤ 1)) :
    Function.Injective (abStabilize n R) := fun u v huv ↦ by
  let x := (h1IntEquivAb (GL (Fin n) R)).symm (Additive.ofMul u)
  let y := (h1IntEquivAb (GL (Fin n) R)).symm (Additive.ofMul v)
  have hxy : glHomologyStabilize ℤ n R ℤ 1 x = glHomologyStabilize ℤ n R ℤ 1 y := by
    apply (h1IntEquivAb (GL (Fin (n + 1)) R)).injective
    have hx := h1IntEquivAb_naturality (glStabilize n R) x
    have hy := h1IntEquivAb_naturality (glStabilize n R) y
    change h1IntEquivAb _ (glHomologyStabilize ℤ n R ℤ 1 x) = _ at hx
    change h1IntEquivAb _ (glHomologyStabilize ℤ n R ℤ 1 y) = _ at hy
    dsimp only [abStabilize] at huv
    simpa [hx, hy, x, y] using congrArg Additive.ofMul huv
  simpa [x, y] using congrArg (h1IntEquivAb (GL (Fin n) R)) (hinj hxy)
/-- Sharpness at `n = 0 < 2` over `ℤ`: `H₁(GL₀(ℤ), ℤ) ⟶ H₁(GL₁(ℤ), ℤ)` is not surjective. -/
theorem not_surjective_glHomologyStabilize_one_zero_int :
    ¬ Function.Surjective (glHomologyStabilize ℤ 0 ℤ ℤ 1) := fun h ↦ by
  have hsub : Subsingleton (GL (Fin 0) ℤ) := ⟨fun _ _ ↦ Units.ext (Matrix.ext fun i ↦ Fin.elim0 i)⟩
  obtain ⟨x, hx⟩ := ab_surjective_of_h1Int_surjective h (unitsToAb 1 (le_refl 1) ℤ (-1))
  obtain ⟨g, rfl⟩ : ∃ g, Group.Abelianization.of g = x := ⟨Quotient.out x, Quotient.out_eq x⟩
  rw [Subsingleton.elim g 1, map_one, map_one] at hx
  exact (by decide : (-1 : ℤˣ) ≠ 1)
    (unitsToAb_injective 1 (le_refl 1) ℤ (hx.symm.trans (map_one _).symm))
/-- `Abelianization (GL (Fin 1) (ZMod 2))` has cardinality `1`. -/
theorem natCard_abelianization_gl_one_zmod_two :
    Nat.card (Group.Abelianization (GL (Fin 1) (ZMod 2))) = 1 := by
  have h1 : ∀ x : ZMod 2, IsUnit x → x = 1 := by decide
  have hsub : Subsingleton (GL (Fin 1) (ZMod 2)) := ⟨fun a b ↦ Units.ext (Matrix.ext fun i j ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    have ha : IsUnit ((a : Matrix (Fin 1) (Fin 1) (ZMod 2)) 0 0) := by
      simpa [Matrix.det_fin_one] using a.det.isUnit
    have hb : IsUnit ((b : Matrix (Fin 1) (Fin 1) (ZMod 2)) 0 0) := by
      simpa [Matrix.det_fin_one] using b.det.isUnit
    rw [h1 _ ha, h1 _ hb])⟩
  have hunique : Unique (Group.Abelianization (GL (Fin 1) (ZMod 2))) := ⟨⟨1⟩, fun x ↦ by
    obtain ⟨g, rfl⟩ : ∃ g, Group.Abelianization.of g = x := ⟨Quotient.out x, Quotient.out_eq x⟩
    rw [Subsingleton.elim g 1, map_one]
    rfl⟩
  exact Nat.card_unique
/-- Group isomorphism `GL₂(𝔽₂)ᵃᵇ ≃* ℤˣ` induced by `GL₂(𝔽₂) ≃* S₃` and `Equiv.Perm.sign`. -/
noncomputable def abelianizationGLTwoZModTwoEquiv :
    Group.Abelianization (GL (Fin 2) (ZMod 2)) ≃* ℤˣ := by
  have hcomm : commutator (Equiv.Perm (Fin 3)) = Equiv.Perm.sign.ker := by
    refine le_antisymm (Subgroup.commutator_le.mpr fun _ _ _ _ ↦ ?_) fun σ hσ ↦ ?_
    · rw [MonoidHom.mem_ker, map_commutatorElement]
      exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)
    · rw [MonoidHom.mem_ker] at hσ
      have hcases : σ = 1 ∨ σ = ⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2⁆ ∨
          σ = ⁅Equiv.swap (1 : Fin 3) 2, Equiv.swap (0 : Fin 3) 1⁆ := by
        revert σ hσ
        decide
      rcases hcases with rfl | rfl | rfl
      · exact one_mem _
      · exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      · exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hsurj : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨Equiv.swap 0 1, Equiv.Perm.sign_swap (by decide)⟩
  exact (MulEquiv.abelianizationCongr (TauCeti.gl2MulEquivPermFinThree (Nat.card_zmod 2))).trans
    ((QuotientGroup.quotientMulEquivOfEq hcomm).trans
      (QuotientGroup.quotientKerEquivOfSurjective Equiv.Perm.sign hsurj))
/-- `Abelianization (GL (Fin 2) (ZMod 2))` has cardinality `2`. -/
theorem natCard_abelianization_gl_two_zmod_two :
    Nat.card (Group.Abelianization (GL (Fin 2) (ZMod 2))) = 2 := by
  let e : ℤˣ ≃ Fin 2 := ⟨fun u ↦ if u = 1 then 0 else 1, fun i ↦ if i = 0 then 1 else -1,
    fun u ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl
      · decide
      · decide,
    Fin.forall_fin_two.mpr ⟨by decide, by decide⟩⟩
  rw [Nat.card_congr abelianizationGLTwoZModTwoEquiv.toEquiv, Nat.card_congr e, Nat.card_fin]
/-- At rank `n = 3 = 2·1 + 1`, `Abelianization (GL (Fin 3) (ZMod 2))` is trivial. -/
theorem subsingleton_abelianization_gl_three_zmod_two :
    Subsingleton (Group.Abelianization (GL (Fin 3) (ZMod 2))) := by
  have hsr : Ring.HasStableRange 2 (ZMod 2) := hasStableRange_two_of_isDedekindDomain (ZMod 2)
  have h1 : ∀ x : ZMod 2, IsUnit x → x = 1 := by decide
  have hsub_units : Subsingleton (ZMod 2)ˣ :=
    ⟨fun u v ↦ Units.ext ((h1 _ u.isUnit).trans (h1 _ v.isUnit).symm)⟩
  exact (abDetEquiv (R := ZMod 2) 3 (le_refl 3)).toEquiv.subsingleton
/-- `GL₃(𝔽₂)` is a perfect group: `commutator (GL (Fin 3) (ZMod 2)) = ⊤`. -/
theorem commutator_gl_three_zmod_two_eq_top : commutator (GL (Fin 3) (ZMod 2)) = ⊤ :=
  top_unique fun g _ ↦ (QuotientGroup.eq_one_iff g).mp
    (@Subsingleton.elim _ subsingleton_abelianization_gl_three_zmod_two (Group.Abelianization.of g)
      1)
/-- Homology sharpness at `n = 1 < 2` over `𝔽₂`: `H₁(GL₁(𝔽₂), ℤ) ⟶ H₁(GL₂(𝔽₂), ℤ)` is not
surjective. -/
theorem not_surjective_glHomologyStabilize_one_one_zmod_two :
    ¬ Function.Surjective (glHomologyStabilize ℤ 1 (ZMod 2) ℤ 1) := fun h ↦ by
  have hne0 : Nat.card (Group.Abelianization (GL (Fin 1) (ZMod 2))) ≠ 0 := by
    rw [natCard_abelianization_gl_one_zmod_two]
    decide
  have hfin : Finite (Group.Abelianization (GL (Fin 1) (ZMod 2))) := Nat.finite_of_card_ne_zero hne0
  have hle := Nat.card_le_card_of_surjective _ (ab_surjective_of_h1Int_surjective h)
  rw [natCard_abelianization_gl_one_zmod_two, natCard_abelianization_gl_two_zmod_two] at hle
  omega
/-- At `n = 2 ≥ 2m = 2`, `abStabilize 2 (ZMod 2)` is surjective (`ℤ/2ℤ ↠ 1`). -/
theorem surjective_abStabilize_two_zmod_two : Function.Surjective (abStabilize 2 (ZMod 2)) := by
  have hsr : Ring.HasStableRange 2 (ZMod 2) := hasStableRange_two_of_isDedekindDomain (ZMod 2)
  exact abStabilize_surjective_of_hasStableRange_two (le_refl 2)
/-- Homology sharpness at `n = 2 < 2m + 1 = 3` over `𝔽₂`: `H₁(GL₂(𝔽₂), ℤ) ⟶ H₁(GL₃(𝔽₂), ℤ)` is
not injective. -/
theorem not_injective_glHomologyStabilize_one_two_zmod_two :
    ¬ Function.Injective (glHomologyStabilize ℤ 2 (ZMod 2) ℤ 1) := fun h ↦ by
  have hunique : Unique (Group.Abelianization (GL (Fin 3) (ZMod 2))) :=
    ⟨⟨1⟩, fun x ↦ @Subsingleton.elim _ subsingleton_abelianization_gl_three_zmod_two x 1⟩
  have hfin : Finite (Group.Abelianization (GL (Fin 3) (ZMod 2))) := Finite.of_fintype _
  have hle := Nat.card_le_card_of_injective _ (ab_injective_of_h1Int_injective h)
  rw [natCard_abelianization_gl_two_zmod_two, Nat.card_unique] at hle
  omega
private noncomputable def gl2IntModTwoSign : GL (Fin 2) ℤ →* ℤˣ :=
  Equiv.Perm.sign.comp <|
    (TauCeti.gl2MulEquivPermFinThree (Nat.card_zmod 2)).toMonoidHom.comp <|
      Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 2))
private lemma gl2IntModTwoSign_transvection :
    gl2IntModTwoSign (TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ℤ)) = -1 := by
  have hmap : Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 2))
      (TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ℤ)) =
      TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ZMod 2) := by
    have h := TauCeti.units_map_mapMatrix_transvectionUnit (Int.castRingHom (ZMod 2))
      (by decide : (0 : Fin 2) ≠ 1) (1 : ℤ)
    rwa [map_one] at h
  let hcard : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  let π : Equiv.Perm (Fin 3) := TauCeti.gl2MulEquivPermFinThree hcard
    (TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ZMod 2))
  have hne1 : π ≠ 1 := fun heq ↦ by
    have h1 := (TauCeti.gl2MulEquivPermFinThree hcard).injective (heq.trans (map_one _).symm)
    have hent := congrArg (fun g : GL (Fin 2) (ZMod 2) ↦
      (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1) h1
    simp [TauCeti.coe_transvectionUnit_eq_one_add_single] at hent
  have hsq : π ^ 2 = 1 := by
    dsimp only [π]
    rw [← map_pow, sq, ← TauCeti.transvectionUnit_add, show (1 : ZMod 2) + 1 = 0 by decide,
      TauCeti.transvectionUnit_zero, map_one]
  have hsign_inv : ∀ σ : Equiv.Perm (Fin 3), σ ≠ 1 → σ ^ 2 = 1 → Equiv.Perm.sign σ = -1 := by decide
  change Equiv.Perm.sign (TauCeti.gl2MulEquivPermFinThree hcard
    (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 2)) _)) = -1
  exact hmap ▸ hsign_inv π hne1 hsq
private lemma gl2IntModTwoSign_glStabilize_one (g : GL (Fin 1) ℤ) :
    gl2IntModTwoSign (glStabilize 1 ℤ g) = 1 := by
  have h00 : Int.castRingHom (ZMod 2) ((g : Matrix (Fin 1) (Fin 1) ℤ) 0 0) = 1 := by
    have hunit : IsUnit ((g : Matrix (Fin 1) (Fin 1) ℤ) 0 0) := by
      simpa [Matrix.det_fin_one] using g.det.isUnit
    rcases Int.isUnit_iff.mp hunit with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hmap1 : Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 2)) (glStabilize 1 ℤ g) = 1 :=
    Units.ext <| Matrix.ext <| Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨by simpa [glStabilize, TauCeti.coe_stabilizeGL_apply] using h00,
        by simp [glStabilize, TauCeti.coe_stabilizeGL_apply]⟩,
       Fin.forall_fin_two.mpr ⟨by simp [glStabilize, TauCeti.coe_stabilizeGL_apply],
        by simp [glStabilize, TauCeti.coe_stabilizeGL_apply]⟩⟩
  dsimp only [gl2IntModTwoSign]
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hmap1, map_one, map_one]
/-- Sharpness at `n = 1 < 2` over `ℤ`: `H₁(GL₁(ℤ), ℤ) ⟶ H₁(GL₂(ℤ), ℤ)` is not surjective. -/
theorem not_surjective_glHomologyStabilize_one_one_int :
    ¬ Function.Surjective (glHomologyStabilize ℤ 1 ℤ ℤ 1) := fun h ↦ by
  obtain ⟨x, hx⟩ := ab_surjective_of_h1Int_surjective h
    (Group.Abelianization.of (TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ℤ)))
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (commutator (GL (Fin 1) ℤ)) x
  have hval := congrArg (Group.Abelianization.lift gl2IntModTwoSign) hx
  change gl2IntModTwoSign (glStabilize 1 ℤ g) =
    gl2IntModTwoSign (TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ℤ)) at hval
  rw [gl2IntModTwoSign_glStabilize_one, gl2IntModTwoSign_transvection] at hval
  exact (by decide : (1 : ℤˣ) ≠ -1) hval
/-- Homology sharpness at `n = 2 < 2m + 1 = 3` over `ℤ`: `H₁(GL₂(ℤ), ℤ) ⟶ H₁(GL₃(ℤ), ℤ)` is not
injective. -/
theorem not_injective_glHomologyStabilize_one_two_int :
    ¬ Function.Injective (glHomologyStabilize ℤ 2 ℤ ℤ 1) := fun h ↦ by
  let t₂ : GL (Fin 2) ℤ := TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ℤ)
  have ht_ne : (Group.Abelianization.of t₂ : Group.Abelianization (GL (Fin 2) ℤ)) ≠ 1 := fun h1 ↦ by
    have hsign : Group.Abelianization.lift gl2IntModTwoSign (Group.Abelianization.of t₂) = 1 :=
      h1 ▸ map_one _
    rw [Group.Abelianization.lift_apply_of, gl2IntModTwoSign_transvection] at hsign
    exact (by decide : (-1 : ℤˣ) ≠ 1) hsign
  have hstab_mem : glStabilize 2 ℤ t₂ ∈ commutator (GL (Fin 3) ℤ) := by
    rw [commutator_gl_eq_elementarySubgroup_of_three_le (le_refl 3)]
    exact TauCeti.map_stabilizeGL_elementarySubgroup_le (Nat.le_succ 2)
      ⟨t₂, TauCeti.transvectionUnit_mem_elementarySubgroup _ _, rfl⟩
  have hstab_eq : abStabilize 2 ℤ (Group.Abelianization.of t₂) = abStabilize 2 ℤ 1 :=
    (map_one (abStabilize 2 ℤ)).symm ▸ (QuotientGroup.eq_one_iff (glStabilize 2 ℤ t₂)).mpr hstab_mem
  exact ht_ne (ab_injective_of_h1Int_injective h hstab_eq)

end PaperLib.Algebra.KTheory.HomologyStability

end
