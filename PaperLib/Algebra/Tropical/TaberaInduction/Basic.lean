module

public import PaperLib.Algebra.Tropical.CramerLift
public import PaperLib.Algebra.Tropical.TaberaInduction.Codimension
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.HahnSeries.Valuation

/-!
# Tabera's Value-Group Theorem, Closedness of Bending Loci, and Dense Valuation Closure

Building on `PaperLib.Algebra.Tropical.TaberaInduction.Codimension` and
`PaperLib.Algebra.Tropical.CramerLift`, this module derives the full value-group cube form of
Tabera's Fundamental Theorem of Tropical Linear Algebra over rank-one valued fields with infinite
residue field, establishes topological closedness of valued bending loci, proves the dense
valuation-closure tropicalization identity, and supplies concrete witnesses over $\mathbb{Q}$ and
the real-exponent Hahn series field $\mathbb{Q}\llbracket t^{\mathbb{R}} \rrbracket$:

1. **Tabera's Theorem on the Value-Group Cube**
   (`AddValuation.mem_tropValImage_of_mem_realValueGroupCube`,
   `AddValuation.tropValImage_eq_valuedIdealTropLocus_inter_realValueGroupCube`,
   `AddValuation.tropValImage_inter_realValueGroupCube_eq_valuedIdealTropLocus`,
   `AddValuation.tropValImage_inter_realValueGroupCube_eq_iInter_circuits`): reducing arbitrary
   weights $p \in \Gamma_v^\iota$ to weight zero via `AddValuation.torusMulLinearEquiv` and
   combining with the circuit tropical basis theorem from
   `PaperLib.Algebra.Tropical.CramerLift`.
2. **Closedness of Bending Loci and Dense Valuation Closure**
   (`AddValuation.isClosed_valuedPolyBendingLocus`,
   `AddValuation.isClosed_valuedLinearBendingLocus`,
   `AddValuation.isClosed_valuedIdealTropLocus`,
   `AddValuation.tropValClosure_eq_valuedIdealTropLocus`,
   `AddValuation.tropValClosure_eq_iInter_circuits`): closedness of polynomial, linear, and ideal
   tropical bending loci in $\mathbb{R}^\iota$, and equality
   $\mathcal{T}_{\mathrm{val}}(V) = \mathcal{T}_v(I(V^\perp)) = \bigcap_c V(\mathrm{trop}_v(c))$
   whenever `Dense (v.realValueGroup : Set ℝ)`, proved by perturbing one anchor coordinate per
   circuit-tie equivalence class into $\Gamma_v$.
3. **Concrete Valued-Field Witnesses** (`AddValuation.instInfiniteResidueFieldTrivRat`,
   `AddValuation.instInfiniteResidueFieldHahnSeriesRealRat`,
   `AddValuation.dense_realValueGroup_hahnSeriesRealRat`,
   `AddValuation.tropValClosure_diagPlane_hahnSeriesRealRat`): non-vacuity and non-tautology
   witnesses over $(\mathbb{Q}, v_0)$ and $\mathbb{Q}\llbracket t^{\mathbb{R}} \rrbracket$.

## Main declarations

* `AddValuation.mem_tropValImage_of_mem_realValueGroupCube`,
  `AddValuation.tropValImage_eq_valuedIdealTropLocus_inter_realValueGroupCube`,
  `AddValuation.tropValImage_inter_realValueGroupCube_eq_valuedIdealTropLocus`,
  `AddValuation.tropValImage_inter_realValueGroupCube_eq_iInter_circuits`: Tabera's codimension-
  induction theorem on $\Gamma_v^\iota$ in ideal and circuit forms.
* `AddValuation.isClosed_valuedPolyBendingLocus`, `AddValuation.isClosed_valuedLinearBendingLocus`,
  `AddValuation.isClosed_valuedIdealTropLocus`: topological closedness of valued tropical bending
  loci in $\mathbb{R}^\iota$.
* `AddValuation.tropValClosure_eq_valuedIdealTropLocus`,
  `AddValuation.tropValClosure_eq_iInter_circuits`: dense-value-group closure equality for linear
  subspaces.
* `AddValuation.infinite_residueField_of_charZero`,
  `AddValuation.instInfiniteResidueFieldTrivRat`,
  `AddValuation.instInfiniteResidueFieldHahnSeriesRealRat`,
  `AddValuation.dense_realValueGroup_hahnSeriesRealRat`,
  `AddValuation.tropValClosure_diagPlane_hahnSeriesRealRat`: concrete witnesses over $\mathbb{Q}$
  and $\mathbb{Q}\llbracket t^{\mathbb{R}} \rrbracket$.
-/

@[expose] public section

namespace AddValuation

section TaberaTheorem

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ)) {ι : Type*} [Fintype ι]

/-- **Tabera's Lifting Theorem on the Value-Group Cube**: over a rank-one valued field $(K, v)$
with infinite residue field $k_v$, every weight $p \in \Gamma_v^\iota$ lying in
$V(\mathrm{trop}_v(r))$ for all nonzero $r \in V^\perp$ belongs to $\mathrm{trop}_v(V)$. -/
theorem mem_tropValImage_of_mem_realValueGroupCube
    [Infinite (IsLocalRing.ResidueField v.valuationSubring)]
    (V : Submodule K (ι → K)) {p : ι → ℝ} (hp : p ∈ v.realValueGroupCube)
    (hbend : ∀ r ∈ V.dotOrthogonal, r ≠ 0 → p ∈ v.valuedLinearBendingLocus r) :
    p ∈ v.tropValImage (V : Set (ι → K)) := by
  choose t ht_ne hvt using hp
  have ht : IsInFieldTorus t := ht_ne
  have hzero_add : (0 : ι → ℝ) + p = p := zero_add p
  rw [← hzero_add, add_mem_tropValImage_iff v ht hvt V]
  let W := V.map (torusMulLinearEquiv ht.inv).toLinearMap
  apply zero_mem_tropValImage_of_forall_mem_valuedLinearBendingLocus v W
  intro r' hr' hr'0
  have hmap_orth := map_torusMulLinearEquiv_dotOrthogonal ht.inv V
  rw [hmap_orth] at hr'
  rcases hr' with ⟨r, hrV, rfl⟩
  change torusMulLinearEquiv ht.inv.inv r ≠ 0 at hr'0
  have hr0 : r ≠ 0 := fun h0 ↦ hr'0 (by simp [h0])
  have hp_bend : (0 : ι → ℝ) + p ∈ v.valuedLinearBendingLocus r := by
    rw [hzero_add]
    exact hbend r hrV hr0
  rw [mem_valuedLinearBendingLocus_add_iff v hvt r] at hp_bend
  change (0 : ι → ℝ) ∈ v.valuedLinearBendingLocus (torusMulLinearEquiv ht.inv.inv r)
  have heq_r : torusMulLinearEquiv ht.inv.inv r = t * r := by
    ext i
    simp
  rwa [heq_r]

/-- Over a rank-one valued field $(K, v)$ with infinite residue field, the torus valuation image
$\mathrm{trop}_v(V)$ equals $\mathcal{T}_v(I(V^\perp)) \cap \Gamma_v^\iota$. -/
theorem tropValImage_eq_valuedIdealTropLocus_inter_realValueGroupCube
    [Infinite (IsLocalRing.ResidueField v.valuationSubring)]
    (V : Submodule K (ι → K)) :
    v.tropValImage (V : Set (ι → K)) =
      v.valuedIdealTropLocus (Submodule.linearIdeal V.dotOrthogonal) ∩ v.realValueGroupCube := by
  refine Set.Subset.antisymm ?_ ?_
  · refine Set.subset_inter ?_ (v.tropValImage_subset_realValueGroupCube (V : Set (ι → K)))
    have hV : (V : Set (ι → K)) = (V.dotOrthogonal.dotOrthogonal : Set (ι → K)) := by
      rw [Submodule.dotOrthogonal_dotOrthogonal]
    rw [hV]
    exact v.tropValImage_dotOrthogonal_subset_valuedIdealTropLocus V.dotOrthogonal
  · rintro p ⟨hp_id, hp_cube⟩
    rw [v.valuedIdealTropLocus_linearIdeal_eq_iInter] at hp_id
    refine v.mem_tropValImage_of_mem_realValueGroupCube V hp_cube fun r hr hr0 ↦ ?_
    exact Set.mem_iInter₂.mp (Set.mem_iInter.mp hp_id r) hr hr0

/-- **Tabera's Codimension-Induction Theorem (Ideal Form)**: for any subspace $V \le K^\iota$ over
a rank-one valued field $(K, v)$ with infinite residue field,
$\mathrm{trop}_v(V) \cap \Gamma_v^\iota = \mathcal{T}_v(I(V^\perp)) \cap \Gamma_v^\iota$. -/
theorem tropValImage_inter_realValueGroupCube_eq_valuedIdealTropLocus
    [Infinite (IsLocalRing.ResidueField v.valuationSubring)]
    (V : Submodule K (ι → K)) :
    v.tropValImage (V : Set (ι → K)) ∩ v.realValueGroupCube =
      v.valuedIdealTropLocus (Submodule.linearIdeal V.dotOrthogonal) ∩ v.realValueGroupCube := by
  rw [Set.inter_eq_left.mpr (v.tropValImage_subset_realValueGroupCube (V : Set (ι → K))),
    v.tropValImage_eq_valuedIdealTropLocus_inter_realValueGroupCube V]

/-- **Tabera's Codimension-Induction Theorem (Circuit Form)**: for any subspace $V \le K^\iota$
over a rank-one valued field $(K, v)$ with infinite residue field,
$\mathrm{trop}_v(V) \cap \Gamma_v^\iota =
\Gamma_v^\iota \cap \bigcap_{c \text{ circuit of } V^\perp} V(\mathrm{trop}_v(c))$. -/
theorem tropValImage_inter_realValueGroupCube_eq_iInter_circuits
    [Infinite (IsLocalRing.ResidueField v.valuationSubring)]
    (V : Submodule K (ι → K)) :
    v.tropValImage (V : Set (ι → K)) ∩ v.realValueGroupCube =
      v.realValueGroupCube ∩
        ⋂ (c : ι → K) (_ : V.dotOrthogonal.IsSubspaceCircuit c),
          v.valuedLinearBendingLocus c := by
  rw [v.tropValImage_inter_realValueGroupCube_eq_valuedIdealTropLocus V,
    v.valuedIdealTropLocus_linearIdeal_eq_iInter_circuits, Set.inter_comm]

end TaberaTheorem

section ClosednessAndDenseClosure

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ)) {ι : Type*}

/-- Every valued polynomial bending locus $V(\mathrm{trop}_v(g)) \subseteq \mathbb{R}^\iota$ is
topologically closed in the product topology on $\mathbb{R}^\iota$. -/
theorem isClosed_valuedPolyBendingLocus (g : MvPolynomial ι K) :
    IsClosed (v.valuedPolyBendingLocus g) := by
  classical
  let termFn : (ι →₀ ℕ) → (ι → ℝ) → ℝ :=
    fun α w ↦ (v (g.coeff α)).untopD 0 + ∑ i ∈ α.support, (α i : ℝ) * w i
  have hcont_sum : ∀ s : Finset ι, ∀ f : ι → (ι → ℝ) → ℝ,
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun w : ι → ℝ ↦ ∑ i ∈ s, f i w) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have h_eq : (fun w : ι → ℝ ↦ ∑ i ∈ insert a s, f i w) =
          fun w ↦ f a w + ∑ i ∈ s, f i w := by
        ext w
        exact Finset.sum_insert ha
      rw [h_eq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hcont_term : ∀ α : ι →₀ ℕ, Continuous (termFn α) := fun α ↦
    continuous_const.add
      (hcont_sum α.support _ fun i _ ↦ continuous_const.mul (continuous_apply i))
  have hcoe_term : ∀ α ∈ g.support, ∀ w : ι → ℝ,
      ((termFn α w : ℝ) : WithTop ℝ) = polyMonomialVal v g w α := fun α hα w ↦ by
    have hne : v (g.coeff α) ≠ ⊤ := v.ne_top_iff.mpr (MvPolynomial.mem_support_iff.mp hα)
    cases hv : v (g.coeff α) with
    | top => exact (hne hv).elim
    | coe c =>
      simp [termFn, polyMonomialVal_apply, Finsupp.sum, hv]
  let pairLocus : (ι →₀ ℕ) → (ι →₀ ℕ) → Set (ι → ℝ) := fun α₁ α₂ ↦
    if α₁ = α₂ then ∅
    else {w : ι → ℝ | termFn α₁ w = termFn α₂ w} ∩
      ⋂ α ∈ g.support, {w : ι → ℝ | termFn α₁ w ≤ termFn α w}
  have heq : v.valuedPolyBendingLocus g =
      ⋃ α₁ ∈ (g.support : Set (ι →₀ ℕ)), ⋃ α₂ ∈ (g.support : Set (ι →₀ ℕ)),
        pairLocus α₁ α₂ := by
    ext w
    rw [mem_valuedPolyBendingLocus_iff]
    simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop]
    constructor
    · rintro ⟨α₁, hα₁, α₂, hα₂, hne, heq_val, hmin⟩
      refine ⟨α₁, hα₁, α₂, hα₂, ?_⟩
      simp only [pairLocus, hne, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨WithTop.coe_inj.mp ?_, fun α hα ↦ WithTop.coe_le_coe.mp ?_⟩
      · rw [hcoe_term α₁ hα₁ w, hcoe_term α₂ hα₂ w, heq_val]
      · rw [hcoe_term α₁ hα₁ w, hcoe_term α hα w]
        exact hmin α hα
    · rintro ⟨α₁, hα₁, α₂, hα₂, hw_mem⟩
      by_cases hne : α₁ = α₂
      · simp [pairLocus, hne] at hw_mem
      · simp only [pairLocus, hne, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_iInter] at hw_mem
        refine ⟨α₁, hα₁, α₂, hα₂, hne, ?_, fun α hα ↦ ?_⟩
        · rw [← hcoe_term α₁ hα₁ w, ← hcoe_term α₂ hα₂ w, hw_mem.1]
        · rw [← hcoe_term α₁ hα₁ w, ← hcoe_term α hα w]
          exact WithTop.coe_le_coe.mpr (hw_mem.2 α hα)
  rw [heq]
  refine g.support.finite_toSet.isClosed_biUnion fun α₁ _ ↦
    g.support.finite_toSet.isClosed_biUnion fun α₂ _ ↦ ?_
  by_cases hne : α₁ = α₂
  · simp [pairLocus, hne]
  · simp only [pairLocus, hne, ↓reduceIte]
    exact (isClosed_eq (hcont_term α₁) (hcont_term α₂)).inter
      (isClosed_biInter fun α _ ↦ isClosed_le (hcont_term α₁) (hcont_term α))

/-- On a finite index type $\iota$, every valued linear bending locus
$V(\mathrm{trop}_v(r)) \subseteq \mathbb{R}^\iota$ is topologically closed. -/
theorem isClosed_valuedLinearBendingLocus [Finite ι] (r : ι → K) :
    IsClosed (v.valuedLinearBendingLocus r) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [← v.valuedPolyBendingLocus_linearForm r]
  exact v.isClosed_valuedPolyBendingLocus (Submodule.linearForm r)

/-- Every valued ideal tropicalization $\mathcal{T}_v(I) \subseteq \mathbb{R}^\iota$ is
topologically closed. -/
theorem isClosed_valuedIdealTropLocus (I : Ideal (MvPolynomial ι K)) :
    IsClosed (v.valuedIdealTropLocus I) :=
  isClosed_biInter fun g _ ↦ isClosed_iInter fun _ ↦ v.isClosed_valuedPolyBendingLocus g

section DenseClosure

private lemma exists_cube_approx_in_iInter_circuits [Finite ι]
    (hdense : Dense (v.realValueGroup : Set ℝ)) (R : Submodule K (ι → K))
    {w : ι → ℝ} (hw : ∀ c : ι → K, R.IsSubspaceCircuit c → w ∈ v.valuedLinearBendingLocus c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ v.realValueGroupCube,
      (∀ i : ι, |p i - w i| < ε) ∧
      ∀ c : ι → K, R.IsSubspaceCircuit c → p ∈ v.valuedLinearBendingLocus c := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let sRel : Setoid ι :=
    { r := fun i j ↦ w i - w j ∈ v.realValueGroup
      iseqv :=
        { refl := fun i ↦ by
            rw [sub_self]
            exact v.realValueGroup.zero_mem
          symm := fun {i j} hij ↦ by
            have hneg := v.realValueGroup.neg_mem hij
            rwa [neg_sub] at hneg
          trans := fun {i j k} hij hjk ↦ by
            have hadd := v.realValueGroup.add_mem hij hjk
            rwa [sub_add_sub_cancel] at hadd } }
  let suppSet : Set (Set ι) := {S : Set ι | ∃ c : ι → K, R.IsSubspaceCircuit c ∧
    Submodule.vecSupport c = S}
  have hsupp_fin : suppSet.Finite := Set.toFinite suppSet
  choose repC hrepC_circ hrepC_supp using fun S : suppSet ↦ S.2
  have hw_rep : ∀ S : suppSet, w ∈ v.valuedLinearBendingLocus (repC S) :=
    fun S ↦ hw (repC S) (hrepC_circ S)
  let gapSet : Set ℝ :=
    {d : ℝ | ∃ (S : suppSet) (i j : ι),
      repC S i ≠ 0 ∧ repC S j ≠ 0 ∧
      (v (repC S i)).untopD 0 + w i < (v (repC S j)).untopD 0 + w j ∧
      d = ((v (repC S j)).untopD 0 + w j) - ((v (repC S i)).untopD 0 + w i)}
  have hgap_fin : gapSet.Finite := by
    let _ : Fintype suppSet := hsupp_fin.fintype
    have hsub : gapSet ⊆ Set.range (fun q : suppSet × ι × ι ↦
        ((v (repC q.1 q.2.2)).untopD 0 + w q.2.2) -
          ((v (repC q.1 q.2.1)).untopD 0 + w q.2.1)) := by
      rintro d ⟨S, i, j, _, _, _, rfl⟩
      exact ⟨(S, i, j), rfl⟩
    exact (Set.finite_range _).subset hsub
  have hgap_pos : ∀ d ∈ gapSet, 0 < d := by
    rintro d ⟨S, i, j, _, _, hlt, rfl⟩
    linarith
  obtain ⟨δ, hδ_pos, hδ_le_ε, hδ_gap⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ d ∈ gapSet, 2 * δ < d := by
    by_cases hne : gapSet.Nonempty
    · let gapFinset := hgap_fin.toFinset
      have hg_ne : gapFinset.Nonempty := hgap_fin.toFinset_nonempty.mpr hne
      let m := gapFinset.inf' hg_ne id
      have hm_pos : 0 < m := by
        rcases Finset.exists_mem_eq_inf' hg_ne id with ⟨d, hd, heq⟩
        have hd_pos : 0 < d := hgap_pos d (hgap_fin.mem_toFinset.mp hd)
        have hm_eq : m = d := heq
        linarith
      refine ⟨min (ε / 2) (m / 3), lt_min (by linarith) (by linarith),
        le_trans (min_le_left _ _) (by linarith), fun d hd ↦ ?_⟩
      have hm_le : m ≤ d := Finset.inf'_le id (hgap_fin.mem_toFinset.mpr hd)
      have hδ_le_m : min (ε / 2) (m / 3) ≤ m / 3 := min_le_right _ _
      linarith
    · exact ⟨ε / 2, by linarith, by linarith, fun d hd ↦ (hne ⟨d, hd⟩).elim⟩
  let Q := Quotient sRel
  let anchor : Q → ι := Quotient.out
  have hshift_exists : ∀ q : Q, ∃ η : ℝ, w (anchor q) + η ∈ v.realValueGroup ∧ |η| < δ := by
    intro q
    have hlt : w (anchor q) - δ < w (anchor q) + δ := by linarith
    obtain ⟨g, hg_mem, hg_oo⟩ := hdense.exists_between hlt
    refine ⟨g - w (anchor q), ?_, ?_⟩
    · rwa [add_sub_cancel]
    · rw [abs_lt]
      exact ⟨by linarith [hg_oo.1], by linarith [hg_oo.2]⟩
  choose η hη_mem hη_abs using hshift_exists
  let p : ι → ℝ := fun i ↦ w i + η (Quotient.mk sRel i)
  have hp_cube : p ∈ v.realValueGroupCube := by
    intro i
    let q := Quotient.mk sRel i
    have hrel : sRel.r i (anchor q) := Quotient.mk_eq_iff_out.mp rfl
    have hsum := v.realValueGroup.add_mem hrel (hη_mem q)
    have heq : (w i - w (anchor q)) + (w (anchor q) + η q) = p i := by
      dsimp [p, q]
      ring
    rwa [heq] at hsum
  have hp_close : ∀ i : ι, |p i - w i| < ε := fun i ↦ by
    have hsub : p i - w i = η (Quotient.mk sRel i) := by simp [p]
    rw [hsub]
    exact lt_of_lt_of_le (hη_abs _) hδ_le_ε
  refine ⟨p, hp_cube, hp_close, fun c hc ↦ ?_⟩
  let S : suppSet := ⟨Submodule.vecSupport c, c, hc, rfl⟩
  obtain ⟨a, ha_ne, hc_eq⟩ :=
    Submodule.exists_smul_eq_of_isSubspaceCircuit_eq_support hc (hrepC_circ S) (hrepC_supp S).symm
  rw [hc_eq]
  have hscale_locus : v.valuedLinearBendingLocus (a • repC S) =
      v.valuedLinearBendingLocus (repC S) := by
    ext u
    rw [mem_valuedLinearBendingLocus_iff, mem_valuedLinearBendingLocus_iff,
      attainsMinTwice_iff, attainsMinTwice_iff]
    cases hva : v a with
    | top => exact (v.ne_top_iff.mpr ha_ne hva).elim
    | coe va =>
      have hterm : ∀ i : ι, v ((a • repC S) i) + (u i : WithTop ℝ) =
          (va : WithTop ℝ) + (v (repC S i) + (u i : WithTop ℝ)) := fun i ↦ by
        rw [Pi.smul_apply, smul_eq_mul, v.map_mul, hva, add_assoc]
      simp_rw [hterm]
      refine exists_congr fun i₁ ↦ exists_congr fun i₂ ↦ and_congr_right fun _ ↦ ?_
      have htop_iff : (va : WithTop ℝ) + (v (repC S i₁) + (u i₁ : WithTop ℝ)) ≠ ⊤ ↔
          v (repC S i₁) + (u i₁ : WithTop ℝ) ≠ ⊤ := by
        simp
      have heq_iff : (va : WithTop ℝ) + (v (repC S i₁) + (u i₁ : WithTop ℝ)) =
            (va : WithTop ℝ) + (v (repC S i₂) + (u i₂ : WithTop ℝ)) ↔
          v (repC S i₁) + (u i₁ : WithTop ℝ) = v (repC S i₂) + (u i₂ : WithTop ℝ) :=
        WithTop.add_left_inj WithTop.coe_ne_top
      have hle_iff : ∀ i : ι,
          (va : WithTop ℝ) + (v (repC S i₁) + (u i₁ : WithTop ℝ)) ≤
            (va : WithTop ℝ) + (v (repC S i) + (u i : WithTop ℝ)) ↔
          v (repC S i₁) + (u i₁ : WithTop ℝ) ≤ v (repC S i) + (u i : WithTop ℝ) :=
        fun _ ↦ WithTop.add_le_add_iff_left WithTop.coe_ne_top
      simp_rw [htop_iff, heq_iff, hle_iff]
  rw [hscale_locus]
  have hwS := hw_rep S
  rw [mem_valuedLinearBendingLocus_iff, attainsMinTwice_iff] at hwS ⊢
  rcases hwS with ⟨i₁, i₂, hi12, hi1_top, hi_eq, hi_min⟩
  have hri₁ : repC S i₁ ≠ 0 := fun h0 ↦ hi1_top (by simp [h0])
  have hri₂ : repC S i₂ ≠ 0 := fun h0 ↦ hi1_top (by rw [hi_eq]; simp [h0])
  have hcoe_val : ∀ {j : ι}, repC S j ≠ 0 →
      v (repC S j) = (((v (repC S j)).untopD 0 : ℝ) : WithTop ℝ) := fun {j} hj ↦ by
    cases hvj : v (repC S j) with
    | top => exact (v.ne_top_iff.mpr hj hvj).elim
    | coe cj => simp
  have heq_real : (v (repC S i₁)).untopD 0 + w i₁ = (v (repC S i₂)).untopD 0 + w i₂ := by
    apply WithTop.coe_inj.mp
    rw [WithTop.coe_add, WithTop.coe_add, ← hcoe_val hri₁, ← hcoe_val hri₂, hi_eq]
  have hrel_12 : w i₁ - w i₂ ∈ v.realValueGroup := by
    have hdiff : w i₁ - w i₂ = (v (repC S i₂)).untopD 0 - (v (repC S i₁)).untopD 0 := by linarith
    rw [hdiff]
    exact v.realValueGroup.sub_mem
      ⟨repC S i₂, hri₂, hcoe_val hri₂⟩ ⟨repC S i₁, hri₁, hcoe_val hri₁⟩
  have hquot_12 : Quotient.mk sRel i₁ = Quotient.mk sRel i₂ := Quotient.sound hrel_12
  have hp_eq : v (repC S i₁) + (p i₁ : WithTop ℝ) = v (repC S i₂) + (p i₂ : WithTop ℝ) := by
    rw [hcoe_val hri₁, hcoe_val hri₂, ← WithTop.coe_add, ← WithTop.coe_add]
    refine congr_arg WithTop.some ?_
    dsimp [p]
    rw [hquot_12]
    linarith
  have hp_top : v (repC S i₁) + (p i₁ : WithTop ℝ) ≠ ⊤ :=
    WithTop.add_ne_top.mpr ⟨v.ne_top_iff.mpr hri₁, WithTop.coe_ne_top⟩
  refine ⟨i₁, i₂, hi12, hp_top, hp_eq, fun j ↦ ?_⟩
  by_cases hrj : repC S j = 0
  · simp [hrj]
  · rw [hcoe_val hri₁, hcoe_val hrj, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
    have hle_j : (v (repC S i₁)).untopD 0 + w i₁ ≤ (v (repC S j)).untopD 0 + w j := by
      apply WithTop.coe_le_coe.mp
      rw [WithTop.coe_add, WithTop.coe_add, ← hcoe_val hri₁, ← hcoe_val hrj]
      exact hi_min j
    rcases eq_or_lt_of_le hle_j with heq_j | hlt_j
    · have hrel_1j : w i₁ - w j ∈ v.realValueGroup := by
        have hdiff : w i₁ - w j = (v (repC S j)).untopD 0 - (v (repC S i₁)).untopD 0 := by linarith
        rw [hdiff]
        exact v.realValueGroup.sub_mem
          ⟨repC S j, hrj, hcoe_val hrj⟩ ⟨repC S i₁, hri₁, hcoe_val hri₁⟩
      have hquot_1j : Quotient.mk sRel i₁ = Quotient.mk sRel j := Quotient.sound hrel_1j
      dsimp [p]
      rw [hquot_1j]
      linarith
    · have hmem_gap : ((v (repC S j)).untopD 0 + w j) - ((v (repC S i₁)).untopD 0 + w i₁) ∈
          gapSet := ⟨S, i₁, j, hri₁, hrj, hlt_j, rfl⟩
      have h2δ := hδ_gap _ hmem_gap
      have hη1 := (abs_lt.mp (hη_abs (Quotient.mk sRel i₁))).2
      have hηj := (abs_lt.mp (hη_abs (Quotient.mk sRel j))).1
      dsimp [p]
      linarith

variable [Fintype ι]

/-- **Tabera's Dense Valuation-Closure Theorem (Ideal Form)**: over a rank-one valued field
$(K, v)$ with infinite residue field and dense real value group $\Gamma_v \subseteq \mathbb{R}$,
$\mathcal{T}_{\mathrm{val}}(V) = \mathcal{T}_v(I(V^\perp))$ for every subspace $V \le K^\iota$. -/
theorem tropValClosure_eq_valuedIdealTropLocus
    [Infinite (IsLocalRing.ResidueField v.valuationSubring)]
    (hdense : Dense (v.realValueGroup : Set ℝ)) (V : Submodule K (ι → K)) :
    v.tropValClosure (V : Set (ι → K)) =
      v.valuedIdealTropLocus (Submodule.linearIdeal V.dotOrthogonal) := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [tropValClosure_def]
    refine closure_minimal ?_ (v.isClosed_valuedIdealTropLocus _)
    have hV : (V : Set (ι → K)) = (V.dotOrthogonal.dotOrthogonal : Set (ι → K)) := by
      rw [Submodule.dotOrthogonal_dotOrthogonal]
    rw [hV]
    exact v.tropValImage_dotOrthogonal_subset_valuedIdealTropLocus V.dotOrthogonal
  · intro w hw
    rw [v.valuedIdealTropLocus_linearIdeal_eq_iInter_circuits] at hw
    have hw_circ : ∀ c : ι → K, V.dotOrthogonal.IsSubspaceCircuit c →
        w ∈ v.valuedLinearBendingLocus c :=
      fun c hc ↦ Set.mem_iInter₂.mp hw c hc
    rw [tropValClosure_def, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨p, hp_cube, hp_close, hp_circ⟩ :=
      exists_cube_approx_in_iInter_circuits v hdense V.dotOrthogonal hw_circ hε
    have hp_mem : p ∈ v.tropValImage (V : Set (ι → K)) ∩ v.realValueGroupCube := by
      rw [v.tropValImage_inter_realValueGroupCube_eq_iInter_circuits V]
      exact ⟨hp_cube, Set.mem_iInter₂.mpr hp_circ⟩
    refine ⟨p, hp_mem.1, ?_⟩
    rw [dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq, abs_sub_comm]
    exact hp_close i

/-- **Tabera's Dense Valuation-Closure Theorem (Circuit Form)**: over a rank-one valued field
$(K, v)$ with infinite residue field and dense real value group $\Gamma_v \subseteq \mathbb{R}$,
$\mathcal{T}_{\mathrm{val}}(V) = \bigcap_{c \text{ circuit of } V^\perp} V(\mathrm{trop}_v(c))$. -/
theorem tropValClosure_eq_iInter_circuits
    [Infinite (IsLocalRing.ResidueField v.valuationSubring)]
    (hdense : Dense (v.realValueGroup : Set ℝ)) (V : Submodule K (ι → K)) :
    v.tropValClosure (V : Set (ι → K)) =
      ⋂ (c : ι → K) (_ : V.dotOrthogonal.IsSubspaceCircuit c),
        v.valuedLinearBendingLocus c := by
  rw [v.tropValClosure_eq_valuedIdealTropLocus hdense V,
    v.valuedIdealTropLocus_linearIdeal_eq_iInter_circuits]

end DenseClosure

end ClosednessAndDenseClosure

section TaberaWitnesses

/-- If $v : K \to \mathbb{R} \cup \{\infty\}$ vanishes on all nonzero integer
casts in a field $K$ (which necessarily forces characteristic zero since $v(0) = \infty$), then
the residue field of `v.valuationSubring` is infinite. -/
theorem infinite_residueField_of_charZero {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℝ))
    (h_int : ∀ z : ℤ, z ≠ 0 → v (z : K) = 0) :
    Infinite (IsLocalRing.ResidueField v.valuationSubring) := by
  refine Infinite.of_injective
    (Int.castRingHom (IsLocalRing.ResidueField v.valuationSubring)) ?_
  intro m n hmn
  by_contra hne
  have hsub_ne : (m - n : ℤ) ≠ 0 := sub_ne_zero.mpr hne
  have hv0 : v ((m - n : ℤ) : K) = 0 := h_int (m - n) hsub_ne
  let dSub : v.valuationSubring := ⟨((m - n : ℤ) : K), hv0.ge⟩
  have hres0 : IsLocalRing.residue v.valuationSubring dSub = 0 := by
    have hcast : dSub = ((m - n : ℤ) : v.valuationSubring) := by
      ext
      simp [dSub]
    have hmn_coe : ((m : ℤ) : IsLocalRing.ResidueField v.valuationSubring) = (n : ℤ) := hmn
    rw [hcast, map_intCast, Int.cast_sub, hmn_coe, sub_self]
  have hpos := (v.mem_maximalIdeal_valuationSubring_iff (x := dSub)).mp
    ((IsLocalRing.residue_eq_zero_iff dSub).mp hres0)
  exact hpos.ne' hv0

/-- The residue field of $\mathbb{Q}$ under `AddValuation.trivRatAddValuation` is infinite. -/
instance instInfiniteResidueFieldTrivRat :
    Infinite (IsLocalRing.ResidueField trivRatAddValuation.valuationSubring) :=
  infinite_residueField_of_charZero trivRatAddValuation fun _ hz ↦
    trivRatAddValuation_apply_of_ne_zero (Int.cast_ne_zero.mpr hz)

/-- Positive non-vacuity witness for `AddValuation.realValueGroupCube` on $\mathbb{Q}^3$. -/
theorem zero_mem_realValueGroupCube_trivRat :
    (0 : Fin 3 → ℝ) ∈ (trivRatAddValuation.realValueGroupCube : Set (Fin 3 → ℝ)) :=
  trivRatAddValuation.zero_mem_realValueGroupCube

/-- Negative non-tautology witness for `AddValuation.realValueGroupCube` under the trivial
valuation on $\mathbb{Q}$: $(1, 0, 0) \notin \Gamma_{v_0}^3 = \{0\}^3$. -/
theorem single_notMem_realValueGroupCube_trivRat :
    (![1, 0, 0] : Fin 3 → ℝ) ∉ (trivRatAddValuation.realValueGroupCube : Set (Fin 3 → ℝ)) := by
  intro h
  rcases h 0 with ⟨t, ht0, hvt⟩
  rw [trivRatAddValuation_apply_of_ne_zero ht0] at hvt
  exact zero_ne_one (WithTop.coe_inj.mp hvt)

/-- Active witness for Tabera's codimension induction over $(\mathbb{Q}, v_0)$: $0 \in \mathbb{R}^3$
lies in `tropValImage trivRatAddValuation` of the plane $x_0 + x_1 + x_2 = 0$. -/
theorem zero_mem_tropValImage_diagPlane_trivRat :
    let V : Submodule ℚ (Fin 3 → ℚ) := (Submodule.span ℚ {Submodule.diagSumRelVec3}).dotOrthogonal
    (0 : Fin 3 → ℝ) ∈ trivRatAddValuation.tropValImage (V : Set (Fin 3 → ℚ)) := by
  intro V
  rw [trivRatAddValuation.tropValImage_eq_valuedIdealTropLocus_inter_realValueGroupCube V,
    Submodule.dotOrthogonal_dotOrthogonal]
  exact ⟨zero_mem_valuedIdealTropLocus_diagPlane, zero_mem_realValueGroupCube_trivRat⟩

/-- The residue field of the real-exponent Hahn series field $\mathbb{Q}\llbracket t^{\mathbb{R}}
\rrbracket$ under `HahnSeries.addVal ℝ ℚ` is infinite (characteristic zero). -/
instance instInfiniteResidueFieldHahnSeriesRealRat :
    Infinite (IsLocalRing.ResidueField (HahnSeries.addVal ℝ ℚ).valuationSubring) := by
  have hz_single : ∀ z : ℤ, ((z : ℤ) : HahnSeries ℝ ℚ) = HahnSeries.single (0 : ℝ) (z : ℚ) := by
    intro z
    rw [← map_intCast (HahnSeries.C : ℚ →+* HahnSeries ℝ ℚ) z]
    rfl
  refine infinite_residueField_of_charZero (HahnSeries.addVal ℝ ℚ) fun z hz ↦ ?_
  have hzq_ne : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  rw [hz_single z, HahnSeries.addVal_apply_of_ne (HahnSeries.single_ne_zero hzq_ne),
    HahnSeries.order_single hzq_ne, WithTop.coe_zero]

/-- The real value group of `HahnSeries.addVal ℝ ℚ` is the entire real line $\mathbb{R}$, hence
dense in $\mathbb{R}$. -/
theorem dense_realValueGroup_hahnSeriesRealRat :
    Dense ((HahnSeries.addVal ℝ ℚ).realValueGroup : Set ℝ) := by
  have htop : ((HahnSeries.addVal ℝ ℚ).realValueGroup : Set ℝ) = Set.univ := by
    ext r
    simp only [SetLike.mem_coe, mem_realValueGroup_iff, Set.mem_univ, iff_true]
    refine ⟨HahnSeries.single r (1 : ℚ), HahnSeries.single_ne_zero one_ne_zero, ?_⟩
    rw [HahnSeries.addVal_apply_of_ne (HahnSeries.single_ne_zero one_ne_zero),
      HahnSeries.order_single one_ne_zero]
  rw [htop]
  exact dense_univ

/-- Active non-vacuity witness for `AddValuation.tropValClosure_eq_iInter_circuits` over the
real-exponent Hahn series field $\mathbb{Q}\llbracket t^{\mathbb{R}} \rrbracket$: for the plane
$x_0 + x_1 + x_2 = 0$, the valuation-closure tropicalization equals the linear bending locus of
$(1, 1, 1)$. -/
theorem tropValClosure_diagPlane_hahnSeriesRealRat :
    let c : Fin 3 → HahnSeries ℝ ℚ := ![1, 1, 1]
    let V : Submodule (HahnSeries ℝ ℚ) (Fin 3 → HahnSeries ℝ ℚ) :=
      (Submodule.span (HahnSeries ℝ ℚ) {c}).dotOrthogonal
    (HahnSeries.addVal ℝ ℚ).tropValClosure (V : Set (Fin 3 → HahnSeries ℝ ℚ)) =
      (HahnSeries.addVal ℝ ℚ).valuedLinearBendingLocus c := by
  intro c V
  rw [(HahnSeries.addVal ℝ ℚ).tropValClosure_eq_iInter_circuits
    dense_realValueGroup_hahnSeriesRealRat V, Submodule.dotOrthogonal_dotOrthogonal]
  have hcirc : (Submodule.span (HahnSeries ℝ ℚ) {c}).IsSubspaceCircuit c := by
    have hc0 : c ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
    refine ⟨Submodule.subset_span (Set.mem_singleton _), hc0, fun d hd hd0 _ ↦ ?_⟩
    rw [Submodule.mem_span_singleton] at hd
    rcases hd with ⟨a, rfl⟩
    have ha0 : a ≠ 0 := fun ha ↦ hd0 (by simp [ha])
    exact Submodule.vecSupport_smul_of_ne_zero ha0 c
  refine Set.Subset.antisymm (fun w hw ↦ Set.mem_iInter₂.mp hw c hcirc) (fun w hw ↦ ?_)
  rw [Set.mem_iInter₂]
  intro d hd
  rcases Submodule.mem_span_singleton.mp hd.1 with ⟨a, rfl⟩
  have ha0 : a ≠ 0 := fun ha ↦ hd.2.1 (by simp [ha])
  have hva_ne_top : HahnSeries.addVal ℝ ℚ a ≠ ⊤ := (HahnSeries.addVal ℝ ℚ).ne_top_iff.mpr ha0
  cases hva : HahnSeries.addVal ℝ ℚ a with
  | top => exact (hva_ne_top hva).elim
  | coe va =>
    rw [mem_valuedLinearBendingLocus_iff, attainsMinTwice_iff] at hw ⊢
    rcases hw with ⟨i₁, i₂, hi12, hi1_top, hi_eq, hi_min⟩
    have hterm : ∀ i : Fin 3,
        HahnSeries.addVal ℝ ℚ ((a • c) i) + (w i : WithTop ℝ) =
          (va : WithTop ℝ) + (HahnSeries.addVal ℝ ℚ (c i) + (w i : WithTop ℝ)) := fun i ↦ by
      rw [Pi.smul_apply, smul_eq_mul, (HahnSeries.addVal ℝ ℚ).map_mul, hva, add_assoc]
    refine ⟨i₁, i₂, hi12, ?_, ?_, fun i ↦ ?_⟩
    · rw [hterm]
      exact WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top, hi1_top⟩
    · rw [hterm, hterm, hi_eq]
    · rw [hterm, hterm]
      exact (WithTop.add_le_add_iff_left WithTop.coe_ne_top).mpr (hi_min i)

end TaberaWitnesses

end AddValuation
