module

public import PaperLib.Analysis.Fourier.DiscreteSpectralSet.BoxInflation
public import PaperLib.Analysis.Fourier.ExponentialBasis.Basic
public import PaperLib.Analysis.Fourier.SpectralMeasure.Fuglede

/-!
# Multi-Cube Spectral and Tiling Transference from $\mathbb{Z}^d$ to $\mathbb{R}^d$

Transfers translational tilings and discrete spectral pairs from the integer lattice `Fin d → ℤ`
to multi-cube domains in `EuclideanSpace ℝ (Fin d)`:

1. **Half-open and compact multi-cube domains (`PaperLib.MeasureTheory.icoMultiCube`,
   `PaperLib.MeasureTheory.closedMultiCube`)**: compactness, Borel measurability, null-set
   equivalence, and exact Lebesgue volume $|\Omega_1|$.
2. **Tiling transference
   (`PaperLib.MeasureTheory.isTranslationalTile_closedMultiCube_of_isComplement`)**:
   every translational tile $\Omega_1 \subseteq \mathbb{Z}^d$ inflates to a compact translational
   tile $\Omega_1 + [0, 1]^d$ of $\mathbb{R}^d$.
3. **Spectral transference
   (`PaperLib.MeasureTheory.isSpectralSet_and_hilbertBasis_closedMultiCube`)**:
   every discrete spectral pair $(\Omega_1, \Lambda_1)$ on $\mathbb{Z}^d$ inflates to a compact
   spectral set $\Omega_2 = \Omega_1 + [0, 1]^d$ whose $L^2(\Omega_2)$ space admits an orthonormal
   `HilbertBasis` of normalized positive-sign exponentials indexed by
   `PaperLib.MeasureTheory.liftedFreqSet`.

## Main definitions

* `PaperLib.MeasureTheory.icoMultiCube`: half-open multi-cube union
  $\bigcup_{p \in \Omega_1} (p + [0, 1)^d)$.
* `PaperLib.MeasureTheory.closedMultiCube`: compact multi-cube union
  $\bigcup_{p \in \Omega_1} (p + [0, 1]^d)$.
* `PaperLib.MeasureTheory.torusLiftVec`: canonical fundamental-domain lift from
  $(\mathbb{R}/\mathbb{Z})^d$ to $[0, 1)^d \subset \mathbb{R}^d$.
* `PaperLib.MeasureTheory.liftedFreqSet`: $\mathbb{Z}^d$-periodic Euclidean frequency lift of
  $\Lambda_1 \subseteq (\mathbb{R}/\mathbb{Z})^d$.

## Main results

* `PaperLib.MeasureTheory.icoMultiCube_def`, `PaperLib.MeasureTheory.mem_icoMultiCube_iff`,
  `PaperLib.MeasureTheory.closedMultiCube_def`, `PaperLib.MeasureTheory.mem_closedMultiCube_iff`,
  `PaperLib.MeasureTheory.isCompact_closedMultiCube`,
  `PaperLib.MeasureTheory.measurableSet_icoMultiCube`,
  `PaperLib.MeasureTheory.measurableSet_closedMultiCube`,
  `PaperLib.MeasureTheory.icoMultiCube_ae_eq_closedMultiCube`,
  `PaperLib.MeasureTheory.volume_icoMultiCube`, `PaperLib.MeasureTheory.volume_closedMultiCube`.
* `PaperLib.MeasureTheory.torusLiftVec_def`, `PaperLib.MeasureTheory.torusLiftVec_apply`,
  `PaperLib.MeasureTheory.torusLiftVec_mem_unitCubeIco`,
  `PaperLib.MeasureTheory.torusLiftVec_injective`,
  `PaperLib.MeasureTheory.expBasisFun_torusLiftVec_zLatticeVec`,
  `PaperLib.MeasureTheory.liftedFreqSet_def`, `PaperLib.MeasureTheory.mem_liftedFreqSet_iff`.
* `PaperLib.MeasureTheory.isTranslationalTile_icoMultiCube_of_isComplement`,
  `PaperLib.MeasureTheory.isTranslationalTile_closedMultiCube_of_isComplement`,
  `PaperLib.MeasureTheory.isSpectralSet_and_hilbertBasis_closedMultiCube`.

## References

* J. C. Lagarias and Y. Wang, *Spectral sets and factorizations of finite abelian groups*,
  Journal of Functional Analysis 145 (1997), no. 1, 73–98, DOI: `10.1006/jfan.1996.3008`.
* T. Tao, *Fuglede's conjecture is false in 5 and higher dimensions*, Mathematical Research Letters
  11 (2004), no. 2, 251–258, DOI: `10.4310/mrl.2004.v11.n2.a8`.
* M. N. Kolountzakis and M. Matolcsi, *Tiles with no spectra*, Forum Mathematicum 18 (2006),
  no. 3, DOI: `10.1515/forum.2006.026`.
* W. Rudin, *Fourier Analysis on Groups*, John Wiley & Sons (1990),
  DOI: `10.1002/9781118165621`, ISBN `978-0-471-52364-2`.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press
  (1995), DOI: `10.1017/cbo9780511623813`.
-/

public section
noncomputable section

open Function _root_.MeasureTheory Set PaperLib
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix Pointwise
  RealInnerProductSpace

/-! ### 2. Multi-cube spectral and tiling transference from $\mathbb{Z}^d$ to $\mathbb{R}^d$ -/

namespace PaperLib.MeasureTheory

section MultiCubeTransference

variable {d : ℕ}

/-- The half-open multi-cube $\Omega_2^\circ(\Omega_1) = \bigcup_{p \in \Omega_1} (p + [0, 1)^d)$
in `EuclideanSpace ℝ (Fin d)`. -/
def icoMultiCube (Ω₁ : Set (Fin d → ℤ)) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ p ∈ Ω₁, zLatticeVec p +ᵥ unitCubeIco d

theorem icoMultiCube_def (Ω₁ : Set (Fin d → ℤ)) :
    icoMultiCube Ω₁ = ⋃ p ∈ Ω₁, zLatticeVec p +ᵥ unitCubeIco d := by
  rfl

@[grind =]
theorem mem_icoMultiCube_iff {Ω₁ : Set (Fin d → ℤ)} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ icoMultiCube Ω₁ ↔ ∃ p ∈ Ω₁, x ∈ zLatticeVec p +ᵥ unitCubeIco d := by
  simp [icoMultiCube_def]

/-- The closed multi-cube $\Omega_2(\Omega_1) = \bigcup_{p \in \Omega_1} (p + [0, 1]^d)$
in `EuclideanSpace ℝ (Fin d)`. -/
def closedMultiCube (Ω₁ : Set (Fin d → ℤ)) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ p ∈ Ω₁, zLatticeVec p +ᵥ unitCube d

theorem closedMultiCube_def (Ω₁ : Set (Fin d → ℤ)) :
    closedMultiCube Ω₁ = ⋃ p ∈ Ω₁, zLatticeVec p +ᵥ unitCube d := by
  rfl

@[grind =]
theorem mem_closedMultiCube_iff {Ω₁ : Set (Fin d → ℤ)} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedMultiCube Ω₁ ↔ ∃ p ∈ Ω₁, x ∈ zLatticeVec p +ᵥ unitCube d := by
  simp [closedMultiCube_def]

/-- For any finite subset $\Omega_1 \subseteq \mathbb{Z}^d$, `closedMultiCube Ω₁` is compact. -/
theorem isCompact_closedMultiCube {Ω₁ : Set (Fin d → ℤ)} (hΩ₁ : Ω₁.Finite) :
    IsCompact (closedMultiCube Ω₁) :=
  hΩ₁.isCompact_biUnion fun p _ ↦ (isCompact_unitCube d).vadd (zLatticeVec p)

private lemma ae_of_ae_smul_measure {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : ℝ≥0∞} (hc : c ≠ 0) {p : α → Prop} (h : ∀ᵐ x ∂(c • μ), p x) :
    ∀ᵐ x ∂μ, p x := by
  rw [ae_iff] at h ⊢
  rw [smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hc

/-- Every `icoMultiCube Ω₁` is Borel measurable (since `Fin d → ℤ` is countable). -/
theorem measurableSet_icoMultiCube (Ω₁ : Set (Fin d → ℤ)) :
    MeasurableSet (icoMultiCube Ω₁) := by
  rw [icoMultiCube_def, Set.biUnion_eq_iUnion]
  exact MeasurableSet.iUnion fun p ↦ (measurableSet_unitCubeIco d).const_vadd (zLatticeVec p.1)

/-- Every `closedMultiCube Ω₁` is Borel measurable. -/
theorem measurableSet_closedMultiCube (Ω₁ : Set (Fin d → ℤ)) :
    MeasurableSet (closedMultiCube Ω₁) := by
  rw [closedMultiCube_def, Set.biUnion_eq_iUnion]
  exact MeasurableSet.iUnion fun p ↦ (measurableSet_unitCube d).const_vadd (zLatticeVec p.1)

/-- `icoMultiCube Ω₁` and `closedMultiCube Ω₁` coincide up to a Lebesgue null set. -/
theorem icoMultiCube_ae_eq_closedMultiCube (Ω₁ : Set (Fin d → ℤ)) :
    icoMultiCube Ω₁ =ᵐ[volume] closedMultiCube Ω₁ := by
  have hs : ∀ (p : Fin d → ℤ) (s₁ s₂ : Set (EuclideanSpace ℝ (Fin d))),
      (zLatticeVec p +ᵥ s₁) \ (zLatticeVec p +ᵥ s₂) = zLatticeVec p +ᵥ (s₁ \ s₂) :=
    fun _ _ _ ↦ by ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem]
  rw [ae_eq_set]
  refine ⟨measure_mono_null (t := ∅) (fun x ⟨hx1, hx2⟩ ↦ ?_) measure_empty, ?_⟩
  · obtain ⟨p, hp, y, hy, rfl⟩ := mem_icoMultiCube_iff.mp hx1
    refine hx2 (mem_closedMultiCube_iff.mpr ⟨p, hp, y, mem_unitCube_iff.mpr fun i ↦ ?_, rfl⟩)
    have hi := mem_unitCubeIco_iff.mp hy i
    exact ⟨hi.1, hi.2.le⟩
  · have hsub : closedMultiCube Ω₁ \ icoMultiCube Ω₁ ⊆
        ⋃ p ∈ Ω₁, (zLatticeVec p +ᵥ unitCube d) \ (zLatticeVec p +ᵥ unitCubeIco d) := by
      rintro x ⟨hx2, hx1⟩
      obtain ⟨p, hp, hx_p⟩ := mem_closedMultiCube_iff.mp hx2
      exact Set.mem_iUnion₂.mpr ⟨p, hp, hx_p,
        fun hmem ↦ hx1 (mem_icoMultiCube_iff.mpr ⟨p, hp, hmem⟩)⟩
    refine measure_mono_null hsub
      ((measure_biUnion_null_iff (Set.countable_univ.mono (Set.subset_univ Ω₁))).mpr fun p _ ↦ ?_)
    rw [hs, measure_vadd]
    exact (ae_eq_set.mp (unitCubeIco_ae_eq_unitCube d)).2

private lemma pairwiseDisjoint_zLatticeVec_unitCubeIco (S : Set (Fin d → ℤ)) :
    S.PairwiseDisjoint (fun p : Fin d → ℤ ↦ zLatticeVec p +ᵥ unitCubeIco d) := by
  intro p₁ _ p₂ _ hp
  change Disjoint _ _
  rw [Set.disjoint_left]
  rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hxy⟩
  apply hp
  ext i
  have hi : (p₁ i : ℝ) + y₁ i = (p₂ i : ℝ) + y₂ i := by
    simpa [vadd_eq_add, PiLp.add_apply] using
      congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) hxy.symm
  have h1 := mem_unitCubeIco_iff.mp hy₁ i
  have h2 := mem_unitCubeIco_iff.mp hy₂ i
  have hlt1 : ((p₁ i - p₂ i : ℤ) : ℝ) < 1 := by push_cast; linarith [h1.1, h2.2]
  have hgt1 : (-1 : ℝ) < ((p₁ i - p₂ i : ℤ) : ℝ) := by push_cast; linarith [h1.2, h2.1]
  have hsub0 : p₁ i - p₂ i = 0 := by
    have ha : (-1 : ℤ) < p₁ i - p₂ i := by exact_mod_cast hgt1
    have hb : p₁ i - p₂ i < (1 : ℤ) := by exact_mod_cast hlt1
    omega
  omega

/-- For any finite subset $\Omega_1 \subseteq \mathbb{Z}^d$, `icoMultiCube Ω₁` has Lebesgue
measure $|\Omega_1|$. -/
theorem volume_icoMultiCube {Ω₁ : Set (Fin d → ℤ)} (hΩ₁ : Ω₁.Finite) :
    volume (icoMultiCube Ω₁) = (Ω₁.ncard : ℝ≥0∞) := by
  classical
  have hu : icoMultiCube Ω₁ = ⋃ p ∈ hΩ₁.toFinset, zLatticeVec p +ᵥ unitCubeIco d := by
    ext x; simp [icoMultiCube_def]
  rw [hu, measure_biUnion_finset
    (fun p₁ _ p₂ _ hne ↦ pairwiseDisjoint_zLatticeVec_unitCubeIco Set.univ
      (Set.mem_univ _) (Set.mem_univ _) hne)
    (fun p _ ↦ (measurableSet_unitCubeIco d).const_vadd _)]
  simp [measure_vadd, volume_unitCubeIco, Set.ncard_eq_toFinset_card Ω₁ hΩ₁]

/-- For any finite subset $\Omega_1 \subseteq \mathbb{Z}^d$, `closedMultiCube Ω₁` has Lebesgue
measure $|\Omega_1|$. -/
theorem volume_closedMultiCube {Ω₁ : Set (Fin d → ℤ)} (hΩ₁ : Ω₁.Finite) :
    volume (closedMultiCube Ω₁) = (Ω₁.ncard : ℝ≥0∞) := by
  rw [← measure_congr (icoMultiCube_ae_eq_closedMultiCube Ω₁), volume_icoMultiCube hΩ₁]

/-- **Tiling transference (`ℤ^d → ℝ^d`, half-open)**: if a nonempty finite set
$\Omega_1 \subseteq \mathbb{Z}^d$ tiles $\mathbb{Z}^d$ by translations, then `icoMultiCube Ω₁` is a
translational tile of $\mathbb{R}^d$. -/
theorem isTranslationalTile_icoMultiCube_of_isComplement {T Ω₁ : Set (Fin d → ℤ)}
    (hΩ₁ : Ω₁.Finite) (hne₁ : Ω₁.Nonempty) (hcomp : AddSubgroup.IsComplement T Ω₁) :
    IsTranslationalTile (icoMultiCube Ω₁) := by
  have hpos : 0 < volume (icoMultiCube Ω₁) := by
    rw [volume_icoMultiCube hΩ₁]
    exact Nat.cast_pos.mpr ((Set.ncard_pos hΩ₁).mpr hne₁)
  have hfin : volume (icoMultiCube Ω₁) < ⊤ := by
    rw [volume_icoMultiCube hΩ₁]; exact ENNReal.natCast_lt_top _
  refine isTranslationalTile_iff.mpr
    ⟨measurableSet_icoMultiCube Ω₁, hpos, hfin, zLatticeVec '' T,
      (Set.countable_univ.mono (Set.subset_univ T)).image zLatticeVec, ?_, ?_⟩
  · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hne_vec
    have hne_t : t₁ ≠ t₂ := fun h ↦ hne_vec (congrArg zLatticeVec h)
    have hdisj : Disjoint (zLatticeVec t₁ +ᵥ icoMultiCube Ω₁)
        (zLatticeVec t₂ +ᵥ icoMultiCube Ω₁) := by
      rw [Set.disjoint_left]
      rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hxy⟩
      obtain ⟨p₁, hp₁, z₁, hz₁, rfl⟩ := mem_icoMultiCube_iff.mp hy₁
      obtain ⟨p₂, hp₂, z₂, hz₂, rfl⟩ := mem_icoMultiCube_iff.mp hy₂
      have heq_cube : zLatticeVec (t₁ + p₁) +ᵥ z₁ = zLatticeVec (t₂ + p₂) +ᵥ z₂ := by
        simpa [vadd_eq_add, zLatticeVec_add, add_assoc] using hxy.symm
      have hnot_disj : ¬ Disjoint (zLatticeVec (t₁ + p₁) +ᵥ unitCubeIco d)
          (zLatticeVec (t₂ + p₂) +ᵥ unitCubeIco d) :=
        Set.not_disjoint_iff.mpr ⟨zLatticeVec (t₁ + p₁) +ᵥ z₁, ⟨z₁, hz₁, rfl⟩,
          heq_cube ▸ ⟨z₂, hz₂, rfl⟩⟩
      have htp_eq : t₁ + p₁ = t₂ + p₂ := by
        by_contra hne_tp
        exact hnot_disj (pairwiseDisjoint_zLatticeVec_unitCubeIco Set.univ (Set.mem_univ _)
          (Set.mem_univ _) hne_tp)
      have hpair := hcomp.1 (a₁ := (⟨t₁, ht₁⟩, ⟨p₁, hp₁⟩)) (a₂ := (⟨t₂, ht₂⟩, ⟨p₂, hp₂⟩)) htp_eq
      exact hne_t (congrArg Subtype.val (Prod.mk.inj hpair).1)
    rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, measure_empty]
  · have hcov : (⋃ v ∈ zLatticeVec '' T, v +ᵥ icoMultiCube Ω₁) = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true, Set.mem_iUnion, exists_prop]
      let m : Fin d → ℤ := fun i ↦ ⌊x i⌋
      obtain ⟨⟨⟨t, ht⟩, ⟨p, hp⟩⟩, htp⟩ := hcomp.2 m
      change t + p = m at htp
      refine ⟨zLatticeVec t, ⟨t, ht, rfl⟩, ?_⟩
      rw [Set.mem_vadd_set]
      refine ⟨zLatticeVec p + (x - zLatticeVec m), mem_icoMultiCube_iff.mpr ⟨p, hp, ?_⟩, ?_⟩
      · refine ⟨x - zLatticeVec m, mem_unitCubeIco_iff.mpr fun i ↦ ?_, rfl⟩
        simp only [PiLp.sub_apply, zLatticeVec_apply, Set.mem_Ico, m]
        exact ⟨sub_nonneg.mpr (Int.floor_le (x i)),
          sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x i))⟩
      · rw [vadd_eq_add, ← add_assoc, ← zLatticeVec_add, htp, add_sub_cancel]
    rw [hcov, Set.sdiff_self, measure_empty]

/-- **Tiling transference (`ℤ^d → ℝ^d`, compact)**: if a nonempty finite set
$\Omega_1 \subseteq \mathbb{Z}^d$ tiles $\mathbb{Z}^d$ by translations, then the compact union of
unit cubes `closedMultiCube Ω₁` is a translational tile of $\mathbb{R}^d$. -/
theorem isTranslationalTile_closedMultiCube_of_isComplement {T Ω₁ : Set (Fin d → ℤ)}
    (hΩ₁ : Ω₁.Finite) (hne₁ : Ω₁.Nonempty) (hcomp : AddSubgroup.IsComplement T Ω₁) :
    IsTranslationalTile (closedMultiCube Ω₁) :=
  (isTranslationalTile_icoMultiCube_of_isComplement hΩ₁ hne₁ hcomp).congr_ae
    (measurableSet_closedMultiCube Ω₁) (icoMultiCube_ae_eq_closedMultiCube Ω₁)

/-- Canonical fundamental-domain lift of $\xi \in (\mathbb{R}/\mathbb{Z})^d$ to
$[0, 1)^d \subset \mathbb{R}^d$. -/
def torusLiftVec (ξ : Fin d → _root_.AddCircle (1 : ℝ)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ (_root_.AddCircle.equivIco (1 : ℝ) (0 : ℝ) (ξ j) : ℝ)

theorem torusLiftVec_def (ξ : Fin d → _root_.AddCircle (1 : ℝ)) :
    torusLiftVec ξ =
      WithLp.toLp 2 fun j ↦ (_root_.AddCircle.equivIco (1 : ℝ) (0 : ℝ) (ξ j) : ℝ) := by
  rfl

@[simp, grind =]
theorem torusLiftVec_apply (ξ : Fin d → _root_.AddCircle (1 : ℝ)) (j : Fin d) :
    torusLiftVec ξ j = (_root_.AddCircle.equivIco (1 : ℝ) (0 : ℝ) (ξ j) : ℝ) := by
  rfl

/-- `torusLiftVec` maps every frequency tuple on `(ℝ / ℤ)^d` into the half-open unit cube
`[0, 1)^d`. -/
theorem torusLiftVec_mem_unitCubeIco (ξ : Fin d → _root_.AddCircle (1 : ℝ)) :
    torusLiftVec ξ ∈ unitCubeIco d := by
  rw [mem_unitCubeIco_iff]
  intro j
  rw [torusLiftVec_apply, Set.mem_Ico]
  have hmem := Set.mem_Ico.mp (_root_.AddCircle.equivIco (1 : ℝ) (0 : ℝ) (ξ j)).2
  exact ⟨hmem.1, by linarith [hmem.2]⟩

/-- `torusLiftVec` is injective on `Fin d → AddCircle (1 : ℝ)`. -/
theorem torusLiftVec_injective :
    Injective
      (torusLiftVec : (Fin d → _root_.AddCircle (1 : ℝ)) → EuclideanSpace ℝ (Fin d)) := by
  intro ξ₁ ξ₂ h
  ext j
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) h
  exact (_root_.AddCircle.equivIco (1 : ℝ) (0 : ℝ)).injective (Subtype.ext hj)

/-- Evaluating `expBasisFun (torusLiftVec ξ)` at a lattice point `zLatticeVec p` recovers the
torus-lattice character `PaperLib.AddCircle.piIntCircleAddChar ξ p`. -/
theorem expBasisFun_torusLiftVec_zLatticeVec (ξ : Fin d → _root_.AddCircle (1 : ℝ))
    (p : Fin d → ℤ) :
    expBasisFun (torusLiftVec ξ) (zLatticeVec p) =
      (AddCircle.piIntCircleAddChar ξ p : ℂ) := by
  rw [AddCircle.piIntCircleAddChar_coe_eq_prod_fourier, expBasisFun_eq_exp, PiLp.inner_apply]
  have hprod : (∏ j : Fin d, fourier (p j) (ξ j)) =
      ∏ j : Fin d,
        Complex.exp (2 * Real.pi * Complex.I * (p j : ℂ) * (torusLiftVec ξ j : ℂ)) :=
    Finset.prod_congr rfl fun j _ ↦ by
      conv_lhs => rw [← _root_.AddCircle.coe_equivIco (p := (1 : ℝ)) (a := (0 : ℝ)) (y := ξ j)]
      rw [fourier_coe_apply, Complex.ofReal_one, div_one]; rfl
  rw [hprod, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial, zLatticeVec_apply]
    push_cast; ring

/-- The $\mathbb{Z}^d$-periodic Euclidean frequency lift
$\Lambda_2(\Lambda_1) = \{\widetilde{\xi} + m : \xi \in \Lambda_1,\; m \in \mathbb{Z}^d\}
\subseteq \mathbb{R}^d$. -/
def liftedFreqSet (Λ₁ : Set (Fin d → _root_.AddCircle (1 : ℝ))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {η | ∃ ξ ∈ Λ₁, ∃ m : Fin d → ℤ, η = torusLiftVec ξ + zLatticeVec m}

theorem liftedFreqSet_def (Λ₁ : Set (Fin d → _root_.AddCircle (1 : ℝ))) :
    liftedFreqSet Λ₁ =
      {η | ∃ ξ ∈ Λ₁, ∃ m : Fin d → ℤ, η = torusLiftVec ξ + zLatticeVec m} := by
  rfl

@[grind =]
theorem mem_liftedFreqSet_iff {Λ₁ : Set (Fin d → _root_.AddCircle (1 : ℝ))}
    {η : EuclideanSpace ℝ (Fin d)} :
    η ∈ liftedFreqSet Λ₁ ↔ ∃ ξ ∈ Λ₁, ∃ m : Fin d → ℤ, η = torusLiftVec ξ + zLatticeVec m :=
  Iff.rfl

private lemma fourierMeasure_normalized_icoMultiCube {Ω₁ : Set (Fin d → ℤ)} (hΩ₁ : Ω₁.Finite)
    (hne₁ : Ω₁.Nonempty) (η : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure ((volume (icoMultiCube Ω₁))⁻¹ • volume.restrict (icoMultiCube Ω₁)) η =
      ((Ω₁.ncard : ℂ)⁻¹ * ∑ p ∈ hΩ₁.toFinset, expChar η (zLatticeVec p)) *
        fourierMeasure (volume.restrict (unitCubeIco d)) η := by
  classical
  have hpos : (0 : ℝ) < Ω₁.ncard := Nat.cast_pos.mpr ((Set.ncard_pos hΩ₁).mpr hne₁)
  rw [fourierMeasure_smul, volume_icoMultiCube hΩ₁,
    show (((Ω₁.ncard : ℝ≥0∞)⁻¹).toReal : ℂ) = (Ω₁.ncard : ℂ)⁻¹ by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hpos,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), Complex.ofReal_inv,
        Complex.ofReal_natCast],
    mul_assoc]
  congr 1
  have hu : icoMultiCube Ω₁ = ⋃ p ∈ hΩ₁.toFinset, zLatticeVec p +ᵥ unitCubeIco d := by
    ext x; simp [icoMultiCube_def]
  rw [fourierMeasure_def, hu]
  have hint : IntegrableOn (expChar η)
      (⋃ p ∈ hΩ₁.toFinset, zLatticeVec p +ᵥ unitCubeIco d) volume := by
    have : IsFiniteMeasure
        (volume.restrict (⋃ p ∈ hΩ₁.toFinset, zLatticeVec p +ᵥ unitCubeIco d)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, ← hu, volume_icoMultiCube hΩ₁]
      exact ENNReal.natCast_lt_top _
    exact integrable_expChar η
  rw [integral_biUnion_finset hΩ₁.toFinset
    (fun p _ ↦ (measurableSet_unitCubeIco d).const_vadd _)
    (fun p₁ _ p₂ _ hne ↦ pairwiseDisjoint_zLatticeVec_unitCubeIco Set.univ
      (Set.mem_univ _) (Set.mem_univ _) hne)
    (fun p hp ↦ hint.mono_set (fun x hx ↦ Set.mem_iUnion₂.mpr ⟨p, hp, hx⟩)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hvadd : zLatticeVec p +ᵥ unitCubeIco d = (· + zLatticeVec p) '' unitCubeIco d := by
    ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem, add_comm]
  rw [hvadd, (measurePreserving_add_right volume (zLatticeVec p)).setIntegral_image_emb
    (measurableEmbedding_addRight (zLatticeVec p)) (expChar η) (unitCubeIco d)]
  simp_rw [expChar_add_right, mul_comm _ (expChar η (zLatticeVec p))]
  rw [integral_const_mul, fourierMeasure_def]

private lemma col_orth_of_isDiscreteSpectralPair {Ω₁ : Set (Fin d → ℤ)}
    {Λ₁ : Set (Fin d → _root_.AddCircle (1 : ℝ))} (hΩ₁ : Ω₁.Finite) (hΛ₁ : Λ₁.Finite)
    (hspec : AddChar.IsDiscreteSpectralPair Ω₁ (AddCircle.piIntCircleAddChar '' Λ₁))
    {p₁ p₂ : Fin d → ℤ} (hp₁ : p₁ ∈ hΩ₁.toFinset) (hp₂ : p₂ ∈ hΩ₁.toFinset) :
    ∑ ξ ∈ hΛ₁.toFinset,
      star (expBasisFun (torusLiftVec ξ) (zLatticeVec p₁)) *
        expBasisFun (torusLiftVec ξ) (zLatticeVec p₂) =
      if p₁ = p₂ then (Ω₁.ncard : ℂ) else 0 := by
  classical
  have hne₁ : Ω₁.Nonempty := hspec.nonempty
  let N : ℕ := Ω₁.ncard
  have hN_pos : 0 < N := (Set.ncard_pos hΩ₁).mpr hne₁
  obtain ⟨hncard_img, _⟩ :=
    (AddChar.isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero hΩ₁ hne₁ hspec.finite_right).mp hspec
  have hncardΛ₁ : Λ₁.ncard = N := by
    rwa [Set.ncard_image_of_injective Λ₁ AddCircle.piIntCircleAddChar_injective] at hncard_img
  have : Finite Ω₁ := hΩ₁.to_subtype
  have : Finite Λ₁ := hΛ₁.to_subtype
  cases nonempty_fintype Ω₁
  cases nonempty_fintype Λ₁
  have hcardΩ₁ : Fintype.card Ω₁ = N := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hcardΛ₁ : Fintype.card Λ₁ = N := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hncardΛ₁]
  let eΩ : Fin N ≃ Ω₁ := (Fintype.equivFinOfCardEq hcardΩ₁).symm
  let eΛ : Fin N ≃ Λ₁ := (Fintype.equivFinOfCardEq hcardΛ₁).symm
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN_pos
  let p_fn : Fin N → (Fin d → ℤ) := fun k ↦ (eΩ k).1
  let c_fn : Fin N → _root_.AddChar (Fin d → ℤ) Circle :=
    fun j ↦ AddCircle.piIntCircleAddChar (eΛ j).1
  have hp_inj : Injective p_fn := Subtype.val_injective.comp eΩ.injective
  have hc_inj : Injective c_fn :=
    AddCircle.piIntCircleAddChar_injective.comp (Subtype.val_injective.comp eΛ.injective)
  have hrange_p : Set.range p_fn = Ω₁ := by
    ext x
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (eΩ k).2, fun hx ↦ ⟨eΩ.symm ⟨x, hx⟩, by simp [p_fn]⟩⟩
  have hrange_c : Set.range c_fn = AddCircle.piIntCircleAddChar '' Λ₁ := by
    ext χ
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨(eΛ j).1, (eΛ j).2, hj⟩,
      fun ⟨ξ, hξ, hχ⟩ ↦ ⟨eΛ.symm ⟨ξ, hξ⟩, by simp [c_fn, hχ]⟩⟩
  have hhad : (AddChar.charEvalMatrix c_fn p_fn).IsHadamard :=
    (AddChar.isHadamard_charEvalMatrix_iff hp_inj c_fn).mpr
      ⟨hc_inj, by rwa [hrange_p, hrange_c]⟩
  let k₁ : Fin N := eΩ.symm ⟨p₁, hΩ₁.mem_toFinset.mp hp₁⟩
  let k₂ : Fin N := eΩ.symm ⟨p₂, hΩ₁.mem_toFinset.mp hp₂⟩
  have htfΛ : hΛ₁.toFinset = (Finset.univ : Finset (Fin N)).map
      ⟨fun j ↦ (eΛ j).1, Subtype.val_injective.comp eΛ.injective⟩ := by
    ext ξ
    simp only [Set.Finite.mem_toFinset, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and]
    exact ⟨fun hξ ↦ ⟨eΛ.symm ⟨ξ, hξ⟩, by simp⟩, fun ⟨j, hj⟩ ↦ hj ▸ (eΛ j).2⟩
  rw [htfΛ, Finset.sum_map]
  have hm := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M k₁ k₂) hhad.conjTranspose_mul
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, AddChar.charEvalMatrix_apply,
    Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one,
    mul_zero] at hm
  have hk_iff : (k₁ = k₂) ↔ (p₁ = p₂) := by
    simp only [k₁, k₂, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
  simp only [← hk_iff]
  change _ = if k₁ = k₂ then (N : ℂ) else 0
  rw [← hm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk]
  rw [expBasisFun_torusLiftVec_zLatticeVec, expBasisFun_torusLiftVec_zLatticeVec]
  have hp₁' : p_fn k₁ = p₁ := by simp [p_fn, k₁]
  have hp₂' : p_fn k₂ = p₂ := by simp [p_fn, k₂]
  simp [c_fn, hp₁', hp₂']

private lemma inj_and_range_neg_liftedFreqSet (Λ₁ : Set (Fin d → _root_.AddCircle (1 : ℝ))) :
    Injective (fun qm : Λ₁ × (Fin d → ℤ) ↦ -(torusLiftVec qm.1.1 + zLatticeVec qm.2)) ∧
      Set.range (fun qm : Λ₁ × (Fin d → ℤ) ↦ -(torusLiftVec qm.1.1 + zLatticeVec qm.2)) =
        (-(liftedFreqSet Λ₁) : Set (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ξ₁, m₁⟩ ⟨ξ₂, m₂⟩ h
    have hpos_eq : torusLiftVec ξ₁.1 + zLatticeVec m₁ =
        torusLiftVec ξ₂.1 + zLatticeVec m₂ := neg_inj.mp h
    have hnot_disj : ¬ Disjoint (zLatticeVec m₁ +ᵥ unitCubeIco d)
        (zLatticeVec m₂ +ᵥ unitCubeIco d) := by
      refine Set.not_disjoint_iff.mpr ⟨zLatticeVec m₁ + torusLiftVec ξ₁.1,
        ⟨torusLiftVec ξ₁.1, torusLiftVec_mem_unitCubeIco ξ₁.1, rfl⟩, ?_⟩
      have heq' : zLatticeVec m₁ + torusLiftVec ξ₁.1 =
          zLatticeVec m₂ + torusLiftVec ξ₂.1 := by
        simpa [add_comm] using hpos_eq
      rw [heq']
      exact ⟨torusLiftVec ξ₂.1, torusLiftVec_mem_unitCubeIco ξ₂.1, rfl⟩
    have hm_eq : m₁ = m₂ := by
      by_contra hne_m
      exact hnot_disj (pairwiseDisjoint_zLatticeVec_unitCubeIco Set.univ (Set.mem_univ _)
        (Set.mem_univ _) hne_m)
    subst hm_eq
    have hξ_eq : torusLiftVec ξ₁.1 = torusLiftVec ξ₂.1 := add_right_cancel hpos_eq
    exact Prod.ext (Subtype.ext (torusLiftVec_injective hξ_eq)) rfl
  · ext x
    simp only [Set.mem_range, Prod.exists, Subtype.exists, Set.mem_neg, mem_liftedFreqSet_iff]
    constructor
    · rintro ⟨ξ, hξ, m, rfl⟩; exact ⟨ξ, hξ, m, by simp⟩
    · rintro ⟨ξ, hξ, m, hxm⟩
      exact ⟨ξ, hξ, m, (neg_eq_iff_eq_neg.mp hxm).symm⟩

private lemma sum_norm_sq_expChar_sub_torusLiftVec {Ω₁ : Set (Fin d → ℤ)}
    {Λ₁ : Set (Fin d → _root_.AddCircle (1 : ℝ))} (hΩ₁ : Ω₁.Finite) (hΛ₁ : Λ₁.Finite)
    (hspec : AddChar.IsDiscreteSpectralPair Ω₁ (AddCircle.piIntCircleAddChar '' Λ₁))
    (η : EuclideanSpace ℝ (Fin d)) :
    (∑ ξ ∈ hΛ₁.toFinset, ‖(Ω₁.ncard : ℂ)⁻¹ * ∑ p ∈ hΩ₁.toFinset,
        expChar (η - torusLiftVec ξ) (zLatticeVec p)‖ ^ 2 : ℝ) = 1 := by
  classical
  let N : ℕ := Ω₁.ncard
  have hN_pos : 0 < N := (Set.ncard_pos hΩ₁).mpr hspec.nonempty
  have hcomplex_eq : ((∑ ξ ∈ hΛ₁.toFinset, ‖(N : ℂ)⁻¹ * ∑ p ∈ hΩ₁.toFinset,
        expChar (η - torusLiftVec ξ) (zLatticeVec p)‖ ^ 2 : ℝ) : ℂ) = 1 := by
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    rw [Complex.ofReal_sum]
    have hsq_term : ∀ ξ ∈ hΛ₁.toFinset,
        ((‖(N : ℂ)⁻¹ * ∑ p ∈ hΩ₁.toFinset,
            expChar (η - torusLiftVec ξ) (zLatticeVec p)‖ ^ 2 : ℝ) : ℂ) =
          ((N : ℂ)⁻¹ * (N : ℂ)⁻¹) * ∑ p₁ ∈ hΩ₁.toFinset, ∑ p₂ ∈ hΩ₁.toFinset,
            (star (expChar η (zLatticeVec p₁)) * expChar η (zLatticeVec p₂)) *
              (star (expBasisFun (torusLiftVec ξ) (zLatticeVec p₁)) *
                expBasisFun (torusLiftVec ξ) (zLatticeVec p₂)) := by
      intro ξ _
      have hsq_c : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z ↦ by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq_c, star_mul', show star ((N : ℂ)⁻¹) = (N : ℂ)⁻¹ by
        rw [Complex.star_def, map_inv₀, Complex.conj_natCast]]
      have hexp_split : ∀ p : Fin d → ℤ,
          expChar (η - torusLiftVec ξ) (zLatticeVec p) =
            expChar η (zLatticeVec p) * expBasisFun (torusLiftVec ξ) (zLatticeVec p) :=
        fun p ↦ by rw [sub_eq_add_neg, expChar_add_left, expBasisFun_def]
      simp_rw [hexp_split]
      have hmul_rearr : ∀ a b c : ℂ, (c * a) * (c * b) = (c * c) * (a * b) :=
        fun _ _ _ ↦ by ring
      rw [hmul_rearr, star_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      rw [star_mul']
      ring
    rw [Finset.sum_congr rfl hsq_term, ← Finset.mul_sum, Finset.sum_comm]
    have hinner_sum : ∀ p₁ ∈ hΩ₁.toFinset,
        (∑ x ∈ hΛ₁.toFinset, ∑ p₂ ∈ hΩ₁.toFinset,
          (star (expChar η (zLatticeVec p₁)) * expChar η (zLatticeVec p₂)) *
            (star (expBasisFun (torusLiftVec x) (zLatticeVec p₁)) *
              expBasisFun (torusLiftVec x) (zLatticeVec p₂))) = (N : ℂ) := by
      intro p₁ hp₁
      rw [Finset.sum_comm]
      have hdiag : ∀ p₂ ∈ hΩ₁.toFinset,
          (∑ x ∈ hΛ₁.toFinset,
            (star (expChar η (zLatticeVec p₁)) * expChar η (zLatticeVec p₂)) *
              (star (expBasisFun (torusLiftVec x) (zLatticeVec p₁)) *
                expBasisFun (torusLiftVec x) (zLatticeVec p₂))) =
            if p₁ = p₂ then (N : ℂ) else 0 := by
        intro p₂ hp₂
        rw [← Finset.mul_sum, col_orth_of_isDiscreteSpectralPair hΩ₁ hΛ₁ hspec hp₁ hp₂]
        by_cases hp12 : p₁ = p₂
        · subst hp12
          simp only [↓reduceIte]
          have hu : star (expChar η (zLatticeVec p₁)) * expChar η (zLatticeVec p₁) = 1 := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              norm_expChar, one_pow, Complex.ofReal_one]
          rw [hu, one_mul]
        · simp [hp12]
      rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq hΩ₁.toFinset p₁ (fun _ ↦ (N : ℂ))]
      have hp₁_mem : p₁ ∈ Ω₁ := hΩ₁.mem_toFinset.mp hp₁
      simp [hp₁_mem]
    rw [Finset.sum_congr rfl hinner_sum, Finset.sum_const, nsmul_eq_mul,
      ← Set.ncard_eq_toFinset_card Ω₁ hΩ₁]
    change ((N : ℂ)⁻¹ * (N : ℂ)⁻¹) * ((N : ℂ) * (N : ℂ)) = 1
    field_simp [hN_ne]
  exact_mod_cast hcomplex_eq

private lemma isSpectralPair_normalized_icoMultiCube {Ω₁ : Set (Fin d → ℤ)}
    {Λ₁ : Set (Fin d → _root_.AddCircle (1 : ℝ))}
    (hspec : AddChar.IsDiscreteSpectralPair Ω₁ (AddCircle.piIntCircleAddChar '' Λ₁)) :
    IsSpectralPair ((volume (icoMultiCube Ω₁))⁻¹ • volume.restrict (icoMultiCube Ω₁))
      (-(liftedFreqSet Λ₁)) := by
  classical
  have hΩ₁ : Ω₁.Finite := hspec.finite_left
  have hne₁ : Ω₁.Nonempty := hspec.nonempty
  have hΛ₁ : Λ₁.Finite :=
    hspec.finite_right.of_finite_image AddCircle.piIntCircleAddChar_injective.injOn
  let N : ℕ := Ω₁.ncard
  have hN_pos : 0 < N := (Set.ncard_pos hΩ₁).mpr hne₁
  have : Finite Λ₁ := hΛ₁.to_subtype
  cases nonempty_fintype Λ₁
  let Ω₂o := icoMultiCube Ω₁
  let Λ₂ := liftedFreqSet Λ₁
  have hvol_o : volume Ω₂o = (N : ℝ≥0∞) := volume_icoMultiCube hΩ₁
  have hpos_o : 0 < volume Ω₂o := by rw [hvol_o]; exact Nat.cast_pos.mpr hN_pos
  have hlt_o : volume Ω₂o < ⊤ := by rw [hvol_o]; exact ENNReal.natCast_lt_top N
  let μo : Measure (EuclideanSpace ℝ (Fin d)) := (volume Ω₂o)⁻¹ • volume.restrict Ω₂o
  have : IsProbabilityMeasure μo := isProbabilityMeasure_normalized_restrict hpos_o hlt_o
  obtain ⟨hinj_lift, hrange_neg⟩ := inj_and_range_neg_liftedFreqSet Λ₁
  change IsSpectralPair μo (-Λ₂)
  rw [isSpectralPair_iff_spectralSum_eq_one]
  intro η
  rw [spectralSum_def, ← hrange_neg]
  let eNeg := Equiv.ofInjective _ hinj_lift
  rw [← eNeg.tsum_eq]
  have hterm_sq : ∀ (ξ : Λ₁) (m : Fin d → ℤ),
      ‖fourierMeasure μo (η + -(torusLiftVec ξ.1 + zLatticeVec m))‖ ^ 2 =
        ‖(N : ℂ)⁻¹ * ∑ p ∈ hΩ₁.toFinset,
            expChar (η - torusLiftVec ξ.1) (zLatticeVec p)‖ ^ 2 *
          ‖fourierMeasure (volume.restrict (unitCubeIco d))
            ((η - torusLiftVec ξ.1) + zLatticeVec (-m))‖ ^ 2 := fun ξ m ↦ by
    have harg : η + -(torusLiftVec ξ.1 + zLatticeVec m) =
        (η - torusLiftVec ξ.1) + zLatticeVec (-m) := by
      rw [zLatticeVec_neg]; abel
    rw [harg, fourierMeasure_normalized_icoMultiCube hΩ₁ hne₁, norm_mul, mul_pow]
    congr 2
    have hsum_z : ∀ p ∈ hΩ₁.toFinset,
        expChar ((η - torusLiftVec ξ.1) + zLatticeVec (-m)) (zLatticeVec p) =
          expChar (η - torusLiftVec ξ.1) (zLatticeVec p) := fun p _ ↦ by
      rw [expChar_add_left]
      have hz1 : expChar (zLatticeVec (-m)) (zLatticeVec p) = 1 := by
        have hi : ⟪zLatticeVec (-m), zLatticeVec p⟫_ℝ =
            ((∑ i : Fin d, (-m) i * p i : ℤ) : ℝ) := by
          rw [PiLp.inner_apply]; simp [zLatticeVec_apply, mul_comm]
        rw [expChar_def, hi, show -(2 * (Real.pi : ℂ) * Complex.I) *
            (((∑ i : Fin d, (-m) i * p i : ℤ) : ℝ) : ℂ) =
            ((-(∑ i : Fin d, (-m) i * p i : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
              push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I _
      rw [hz1, mul_one]
    rw [Finset.sum_congr rfl hsum_z]
  have hunit_sum : ∀ ζ : EuclideanSpace ℝ (Fin d),
      (∑' m : Fin d → ℤ, ‖fourierMeasure (volume.restrict (unitCubeIco d))
        (ζ + zLatticeVec (-m))‖ ^ 2) = 1 := fun ζ ↦ by
    have : IsProbabilityMeasure (volume.restrict (unitCubeIco d)) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_unitCubeIco]⟩
    rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq]
    simp only [Equiv.neg_apply, neg_neg]
    have hQ := (isSpectralPair_iff_spectralSum_eq_one
      (μ := volume.restrict (unitCubeIco d))
      (Λ := Set.range (zLatticeVec (d := d)))).mp
      (isSpectralPair_restrict_unitCubeIco d) ζ
    rw [spectralSum_def] at hQ
    let ez := Equiv.ofInjective _ (zLatticeVec_injective d)
    rw [← ez.tsum_eq] at hQ
    exact hQ
  have hunit_summable : ∀ ζ : EuclideanSpace ℝ (Fin d),
      Summable (fun m : Fin d → ℤ ↦ ‖fourierMeasure (volume.restrict (unitCubeIco d))
        (ζ + zLatticeVec (-m))‖ ^ 2) := fun ζ ↦ by
    by_contra hns
    linarith [tsum_eq_zero_of_not_summable hns, hunit_sum ζ]
  have hprod_tsum : (∑' qm : Λ₁ × (Fin d → ℤ),
      ‖fourierMeasure μo (η + (eNeg qm).1)‖ ^ 2) =
      ∑ ξ : Λ₁, ‖(N : ℂ)⁻¹ * ∑ p ∈ hΩ₁.toFinset,
        expChar (η - torusLiftVec ξ.1) (zLatticeVec p)‖ ^ 2 := by
    have hsum_pair : Summable (fun qm : Λ₁ × (Fin d → ℤ) ↦
        ‖fourierMeasure μo (η + (eNeg qm).1)‖ ^ 2) := by
      rw [summable_prod_of_nonneg fun _ ↦ sq_nonneg _]
      exact ⟨fun ξ ↦ by
        change Summable (fun m ↦ ‖fourierMeasure μo
          (η + -(torusLiftVec ξ.1 + zLatticeVec m))‖ ^ 2)
        simp_rw [hterm_sq ξ]
        exact (hunit_summable _).mul_left _, hasSum_fintype _ |>.summable⟩
    rw [hsum_pair.tsum_prod, tsum_fintype]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    change (∑' m : Fin d → ℤ,
      ‖fourierMeasure μo (η + -(torusLiftVec ξ.1 + zLatticeVec m))‖ ^ 2) = _
    simp_rw [hterm_sq ξ]
    rw [tsum_mul_left, hunit_sum, mul_one]
  rw [hprod_tsum]
  have htfΛ : hΛ₁.toFinset =
      (Finset.univ : Finset Λ₁).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext ξ; simp
  have hsum_fin : (∑ ξ : Λ₁, ‖(N : ℂ)⁻¹ * ∑ p ∈ hΩ₁.toFinset,
        expChar (η - torusLiftVec ξ.1) (zLatticeVec p)‖ ^ 2) =
      ∑ ξ ∈ hΛ₁.toFinset, ‖(N : ℂ)⁻¹ * ∑ p ∈ hΩ₁.toFinset,
        expChar (η - torusLiftVec ξ) (zLatticeVec p)‖ ^ 2 := by
    rw [htfΛ, Finset.sum_map]; rfl
  rw [hsum_fin]
  exact sum_norm_sq_expChar_sub_torusLiftVec hΩ₁ hΛ₁ hspec η

private lemma hilbertBasis_closedMultiCube_of_isSpectralPair {Ω₁ : Set (Fin d → ℤ)}
    (hΩ₁ : Ω₁.Finite) (hne₁ : Ω₁.Nonempty) {Λ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hpair_o : IsSpectralPair
      ((volume (icoMultiCube Ω₁))⁻¹ • volume.restrict (icoMultiCube Ω₁)) (-Λ₂)) :
    IsSpectralSet (closedMultiCube Ω₁) ∧
      ∃ (hfin : volume (closedMultiCube Ω₁) ≠ ⊤)
        (b : HilbertBasis Λ₂ ℂ
          (Lp ℂ 2 (volume.restrict (closedMultiCube Ω₁)))),
        ∀ η : Λ₂,
          b η = (((volume.real (closedMultiCube Ω₁)).sqrt : ℂ)⁻¹) •
            expBasisLp (closedMultiCube Ω₁) hfin η.1 := by
  let N : ℕ := Ω₁.ncard
  have hN_pos : 0 < N := (Set.ncard_pos hΩ₁).mpr hne₁
  let Ω₂o := icoMultiCube Ω₁
  let Ω₂ := closedMultiCube Ω₁
  have hvol_o : volume Ω₂o = (N : ℝ≥0∞) := volume_icoMultiCube hΩ₁
  have hvol_c : volume Ω₂ = (N : ℝ≥0∞) := volume_closedMultiCube hΩ₁
  have hpos_o : 0 < volume Ω₂o := by rw [hvol_o]; exact Nat.cast_pos.mpr hN_pos
  have hlt_o : volume Ω₂o < ⊤ := by rw [hvol_o]; exact ENNReal.natCast_lt_top N
  let μo : Measure (EuclideanSpace ℝ (Fin d)) := (volume Ω₂o)⁻¹ • volume.restrict Ω₂o
  have hspec_o : IsSpectralSet Ω₂o :=
    isSpectralSet_iff.mpr ⟨measurableSet_icoMultiCube Ω₁, hpos_o, hlt_o, ⟨-Λ₂, hpair_o⟩⟩
  have hspec_c : IsSpectralSet Ω₂ :=
    hspec_o.congr_ae (measurableSet_closedMultiCube Ω₁) (icoMultiCube_ae_eq_closedMultiCube Ω₁)
  have hfin_c : volume Ω₂ ≠ ⊤ := hspec_c.volume_lt_top.ne
  have hpos_c : 0 < volume Ω₂ := hspec_c.volume_pos
  have hlt_c : volume Ω₂ < ⊤ := hspec_c.volume_lt_top
  have hrest_eq : volume.restrict Ω₂o = volume.restrict Ω₂ :=
    Measure.restrict_congr_set (icoMultiCube_ae_eq_closedMultiCube Ω₁)
  let μc : Measure (EuclideanSpace ℝ (Fin d)) := (volume Ω₂)⁻¹ • volume.restrict Ω₂
  have hμ_eq : μo = μc := by
    dsimp only [μo, μc]; rw [hvol_o, hvol_c, hrest_eq]
  have hpair_c : IsSpectralPair μc (-Λ₂) := hμ_eq ▸ hpair_o
  have : IsProbabilityMeasure μc := isProbabilityMeasure_normalized_restrict hpos_c hlt_c
  have : IsFiniteMeasure (volume.restrict Ω₂) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hlt_c⟩
  have hvol_real : volume.real Ω₂ = (N : ℝ) := by
    rw [Measure.real_def, hvol_c, ENNReal.toReal_natCast]
  have hvol_real_pos : 0 < volume.real Ω₂ := by
    rw [hvol_real]; exact Nat.cast_pos.mpr hN_pos
  let s_norm : ℂ := ((volume.real Ω₂).sqrt : ℂ)⁻¹
  have hs_ne : s_norm ≠ 0 := by
    dsimp only [s_norm]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hvol_real_pos).ne')
  let v : Λ₂ → Lp ℂ 2 (volume.restrict Ω₂) := fun η ↦ s_norm • expBasisLp Ω₂ hfin_c η.1
  have horth_v : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro η₁ η₂
    by_cases hη : η₁ = η₂
    · subst hη
      simp only [↓reduceIte, v]
      have hv_sq : ‖s_norm • expBasisLp Ω₂ hfin_c η₁.1‖ ^ 2 = 1 := by
        dsimp only [s_norm]
        rw [norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
          Real.sq_sqrt hvol_real_pos.le, norm_expBasisLp_sq, ← Measure.real_def,
          inv_mul_cancel₀ hvol_real_pos.ne']
      have hv1 : ‖s_norm • expBasisLp Ω₂ hfin_c η₁.1‖ = 1 :=
        (sq_eq_one_iff.mp hv_sq).resolve_right
          (by linarith [norm_nonneg (s_norm • expBasisLp Ω₂ hfin_c η₁.1)])
      rw [inner_self_eq_norm_sq_to_K, hv1]
      simp
    · simp only [hη, ↓reduceIte, v]
      rw [inner_smul_left, inner_smul_right, inner_expBasisLp_eq_integral]
      have hne_neg : (-η₁.1) ≠ (-η₂.1) := fun h ↦ hη (Subtype.ext (neg_inj.mp h))
      have ho_μ := (orthonormal_expCharLp_iff μc (-Λ₂)).mp hpair_c.orthonormal
        (-η₁.1) (Set.mem_neg.mpr (by simp)) (-η₂.1) (Set.mem_neg.mpr (by simp)) hne_neg
      rw [show (-η₂.1) - (-η₁.1) = -(η₂.1 - η₁.1) by abel] at ho_μ
      dsimp only [μc] at ho_μ
      rw [fourierMeasure_smul, hvol_c] at ho_μ
      have hinv_ne : ((((N : ℝ≥0∞)⁻¹).toReal : ℝ) : ℂ) ≠ 0 := by
        have hpN : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hpN,
          ENNReal.toReal_ofReal (inv_nonneg.mpr hpN.le)]
        exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hpN.ne')
      have hfm0 : fourierMeasure (volume.restrict Ω₂) (-(η₂.1 - η₁.1)) = 0 :=
        (mul_eq_zero.mp ho_μ).resolve_left hinv_ne
      rw [fourierMeasure_def] at hfm0
      have hint_eq : (∫ x in Ω₂, expBasisFun (η₂.1 - η₁.1) x) =
          ∫ x, expChar (-(η₂.1 - η₁.1)) x ∂volume.restrict Ω₂ := rfl
      rw [hint_eq, hfm0, mul_zero, mul_zero]
  have hbot_v : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have hf_orth : ∀ η : Λ₂, ⟪expBasisLp Ω₂ hfin_c η.1, f⟫_ℂ = 0 := fun η ↦ by
      have hv0 : ⟪v η, f⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨η, rfl⟩)
      dsimp only [v] at hv0
      rw [inner_smul_left] at hv0
      exact (mul_eq_zero.mp hv0).resolve_left (star_ne_zero.mpr hs_ne)
    have hcinv_top : (volume Ω₂)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hpos_c.ne'
    have hcinv_zero : (volume Ω₂)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hfin_c
    have hf_memμ : MemLp f 2 μc := (Lp.memLp f).smul_measure hcinv_top
    let fμ : Lp ℂ 2 μc := hf_memμ.toLp f
    have hfμ_orth : ∀ l : (-Λ₂ : Set (EuclideanSpace ℝ (Fin d))),
        ⟪expCharLp μc l.1, fμ⟫_ℂ = 0 := fun l ↦ by
      have hl_mem : -l.1 ∈ Λ₂ := Set.mem_neg.mp l.2
      have hinner_ν := hf_orth ⟨-l.1, hl_mem⟩
      rw [L2.inner_def] at hinner_ν ⊢
      dsimp only [μc]
      rw [integral_smul_measure]
      have hae_ν : (fun x ↦ ⟪(expCharLp μc l.1 : EuclideanSpace ℝ (Fin d) → ℂ) x,
            (fμ : EuclideanSpace ℝ (Fin d) → ℂ) x⟫_ℂ) =ᵐ[volume.restrict Ω₂]
          fun x ↦ ⟪(expBasisLp Ω₂ hfin_c (-l.1) : EuclideanSpace ℝ (Fin d) → ℂ) x,
            (f : EuclideanSpace ℝ (Fin d) → ℂ) x⟫_ℂ := by
        have h1 : (expCharLp μc l.1 : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω₂]
            expChar l.1 :=
          ae_of_ae_smul_measure hcinv_zero (expCharLp_ae_eq μc l.1)
        have h2 : (fμ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω₂] f :=
          ae_of_ae_smul_measure hcinv_zero (MemLp.coeFn_toLp hf_memμ)
        have h3 := coeFn_expBasisLp Ω₂ hfin_c (-l.1)
        filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
        rw [hx1, hx2, hx3, expBasisFun_def, neg_neg]
      rw [integral_congr_ae hae_ν, hinner_ν, smul_zero]
    let Z : Set (Lp ℂ 2 μc) := {g | ⟪g, fμ⟫_ℂ = 0}
    have hZ_closed : IsClosed Z :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hspan_sub : (Submodule.span ℂ
        (Set.range fun l : (-Λ₂ : Set _) ↦ expCharLp μc l.1) : Set (Lp ℂ 2 μc)) ⊆ Z := by
      intro g hg
      change ⟪g, fμ⟫_ℂ = 0
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨l, rfl⟩; exact hfμ_orth l
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro a x _ hx; rw [inner_smul_left, hx, mul_zero]
    have htop_sub : ((⊤ : Submodule ℂ (Lp ℂ 2 μc)) : Set (Lp ℂ 2 μc)) ⊆ Z := by
      rw [← hpair_c.dense_span]
      exact closure_minimal hspan_sub hZ_closed
    have hfμ0_inner : ⟪fμ, fμ⟫_ℂ = 0 := htop_sub (Set.mem_univ fμ)
    have hfμ0 : fμ = 0 := inner_self_eq_zero.mp hfμ0_inner
    have hae_μ : (f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μc] 0 := by
      refine (MemLp.coeFn_toLp hf_memμ).symm.trans ?_
      change (fμ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μc] 0
      rw [hfμ0]
      exact Lp.coeFn_zero ℂ 2 μc
    have hae_ν0 : (f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω₂]
        ((0 : Lp ℂ 2 (volume.restrict Ω₂)) : EuclideanSpace ℝ (Fin d) → ℂ) :=
      Filter.EventuallyEq.trans (ae_of_ae_smul_measure hcinv_zero hae_μ)
        (Lp.coeFn_zero ℂ 2 (volume.restrict Ω₂)).symm
    exact Lp.ext_iff.mpr hae_ν0
  let b := HilbertBasis.mkOfOrthogonalEqBot horth_v hbot_v
  exact ⟨hspec_c, hfin_c, b,
    fun η ↦ congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot horth_v hbot_v) η⟩

/-- **Spectral transference (`ℤ^d → ℝ^d`, compact)**: if $(\Omega_1, \Lambda_1)$ is a discrete
spectral pair on `Fin d → ℤ` (with $\Lambda_1 \subseteq (\mathbb{R}/\mathbb{Z})^d$), then
`Ω₂ = closedMultiCube Ω₁` is a spectral set in `EuclideanSpace ℝ (Fin d)` and `L^2(Ω₂)` admits an
orthonormal `HilbertBasis` of normalized positive-sign exponentials indexed by
`liftedFreqSet Λ₁`. -/
theorem isSpectralSet_and_hilbertBasis_closedMultiCube {Ω₁ : Set (Fin d → ℤ)}
    {Λ₁ : Set (Fin d → _root_.AddCircle (1 : ℝ))}
    (hspec : AddChar.IsDiscreteSpectralPair Ω₁ (AddCircle.piIntCircleAddChar '' Λ₁)) :
    IsSpectralSet (closedMultiCube Ω₁) ∧
      ∃ (hfin : volume (closedMultiCube Ω₁) ≠ ⊤)
        (b : HilbertBasis (liftedFreqSet Λ₁) ℂ
          (Lp ℂ 2 (volume.restrict (closedMultiCube Ω₁)))),
        ∀ η : liftedFreqSet Λ₁,
          b η = (((volume.real (closedMultiCube Ω₁)).sqrt : ℂ)⁻¹) •
            expBasisLp (closedMultiCube Ω₁) hfin η.1 :=
  hilbertBasis_closedMultiCube_of_isSpectralPair hspec.finite_left hspec.nonempty
    (isSpectralPair_normalized_icoMultiCube hspec)

end MultiCubeTransference

end PaperLib.MeasureTheory
