module

public import PaperLib.Meta.Megatheorem
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsMaximum
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Semibiorthogonal
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.StoneIrredundance
public import Mathlib.Analysis.Normed.Lp.lpSpace

import PaperLib.SetTheory.BanachBiorthogonalConsistency.Consistency
import PaperLib.SetTheory.BanachBiorthogonalConsistency.TodorcevicIrredundant
import PaperLib.SetTheory.BanachBiorthogonalConsistency.KunenLine
import PaperLib.SetTheory.BanachBiorthogonalConsistency.FiberReflection
import PaperLib.Topology.Connected.Lindenstrauss

/-!
# Canonical Forcing-Separation Pillars for Biorthogonal Systems in Banach Spaces

This module brings together the four canonical peer-reviewed ZFC and forcing-axiom pillar theorems
governing set-theoretic independence of uncountable biorthogonal and semibiorthogonal systems in
nonseparable Banach spaces and Boolean algebras, pairs each pillar with unconditional base-case
witnesses and hypothesis-sharpness counterexamples (proved under standard Lean axioms), and derives
their full suite of corollaries:

1. **Base cases and sharpness (12 theorems under standard Lean axioms)**
   (`\label{prop:bbc-fs-base-and-sharpness}`):
   discrete one-point compactifications of $\omega_1$ and $\omega_2$,
   $\ell^\infty(\omega_1, \mathbb{R})$, $C(\mathrm{OnePoint}(\omega_1), \mathbb{R})$, power-set
   Boolean algebras on $\mathrm{Fin}\, 3$, $\omega_1$, and $\omega_2$, and their Stone spaces,
   paired with sharpness counterexamples for each critical hypothesis.
2. **Four canonical pillar theorems (3 proved theorems under standard Lean axioms + 1 `megatheorem`
   pillar)**:
   - Kunen's $\mathsf{CH}$ scattered compact strong S-space theorem (proved under standard Lean
     axioms via `KunenLine`);
   - Todorčević's $\mathsf{MA}(\aleph_1)$ Boolean irredundance theorem (proved under standard Lean
     axioms via `TodorcevicIrredundant`);
   - Todorčević's $\mathsf{MM}$ nonseparable Banach space biorthogonal theorem (`megatheorem`
     pillar);
   - Todorčević's ZFC $d(C(K, \mathbb{R})) > \aleph_1$ semibiorthogonal density theorem (proved
     under standard Lean axioms via `FiberReflection`).
3. **Corollaries (15 proved corollaries under standard Lean axioms + 6 `@[megatheorem_corollary]`
   corollaries)**:
   Kunen $\mathsf{CH}$ Banach obstructions (3 proved); $\mathsf{MA} + \neg\mathsf{CH}$ /
   $\mathsf{MM}$ irredundance, nice $2$-supported Stone biorthogonal systems, and spatial Stone
   duality (8 proved); unit-bounded biorthogonal systems, minimal families, refutation of Kunen
   compacta under $\mathsf{MM}$, and the $\mathsf{CH}$ vs. $\mathsf{MM}$ dichotomy (6
   `@[megatheorem_corollary]`); and ZFC weight, contrapositive density/weight, and Stone-spectrum
   semibiorthogonal bounds (4 proved).

## Main results

- Base-case and sharpness witnesses (under standard Lean axioms):
  `ContinuousMap.exists_compact_t2_scattered_omega_one_semibiorthogonal_base`,
  `ContinuousMap.exists_nonseparable_omega_one_halfBiorthogonal_base`,
  `ContinuousMap.not_isKunenCompactum_secondCountable_and_unitInterval`,
  `BooleanAlgebra.exists_uncountable_isIrredundant_and_stone_biorthogonal_base`,
  `BooleanAlgebra.exists_finite_isIrredundant_base`,
  `BooleanAlgebra.not_exists_omega_one_isIrredundant_countable_sharpness`,
  `NormedSpace.exists_nonseparable_banach_omega_one_isBiorthogonal_base`,
  `NormedSpace.exists_compact_continuousMap_omega_one_isBiorthogonal_base`,
  `NormedSpace.not_exists_omega_one_isBiorthogonal_of_separable_sharpness`,
  `ContinuousMap.exists_compact_density_gt_aleph_one_semibiorthogonal_base`,
  `ContinuousMap.exists_stoneSpectrum_density_gt_aleph_one_semibiorthogonal_base`,
  `ContinuousMap.not_exists_omega_one_isSemibiorthogonal_density_le_aleph_one_sharpness`.
- Proved canonical pillar theorems (under standard Lean axioms):
  `ContinuousMap.kunen_exists_isKunenCompactum_of_ch`,
  `BooleanAlgebra.todorcevic_exists_omega_one_isIrredundant_of_ma_aleph_one`,
  `ContinuousMap.todorcevic_exists_omega_one_isSemibiorthogonal_of_aleph_one_lt_density`.
- Axiomatized canonical `megatheorem` pillar:
  `NormedSpace.todorcevic_exists_omega_one_isBiorthogonal_of_mm`.
- Proved corollaries of Kunen's `CH` theorem (under standard Lean axioms):
  `ContinuousMap.exists_nonseparable_continuousMap_forall_isBiorthogonal_countable_of_ch`,
  `ContinuousMap.exists_continuousMap_semibiorthogonal_not_uncountable_biorthogonal_of_ch`,
  `NormedSpace.exists_nonseparable_banach_forall_isBiorthogonal_countable_of_ch`.
- Proved corollaries of Todorčević's `MA(ℵ₁)` theorem (under standard Lean axioms):
  `BooleanAlgebra.exists_omega_one_isIrredundant_of_martinsAxiomFull_not_ch`,
  `BooleanAlgebra.exists_omega_one_isIrredundant_of_martinsMaximum`,
  `BooleanAlgebra.exists_omega_one_isIrredundant_of_aleph_one_le_mk_of_martinsAxiom`,
  `StoneSpectrum.exists_omega_one_nice_biorthogonal_of_martinsAxiom`,
  `StoneSpectrum.exists_omega_one_isBoundedBiorthogonal_of_not_separable_of_martinsAxiom`,
  `ContinuousMap.exists_omega_one_boundedBiorthogonal_of_totallyDisconnected_of_ma`,
  `ContinuousMap.tfae_not_separable_of_totallyDisconnected_of_ma`,
  `ContinuousMap.separable_iff_forall_isBiorthogonal_countable_of_totallyDisconnected_of_ma`.
- `@[megatheorem_corollary]` consequences of Todorčević's `MM` theorem:
  `NormedSpace.exists_omega_one_isBiorthogonal_of_aleph_one_le_density_of_martinsMaximum`,
  `NormedSpace.exists_omega_one_unit_isBoundedBiorthogonal_of_martinsMaximum`,
  `NormedSpace.exists_omega_one_isMinimalFamily_of_martinsMaximum`,
  `NormedSpace.separableSpace_iff_forall_isBiorthogonal_countable_of_martinsMaximum`,
  `NormedSpace.banach_biorthogonal_ch_vs_mm_separation`,
  `ContinuousMap.not_exists_isKunenCompactum_of_martinsMaximum`.
- Proved corollaries of Todorčević's ZFC semibiorthogonal theorem (under standard Lean axioms):
  `ContinuousMap.exists_omega_one_isSemibiorthogonal_of_aleph_one_lt_weight`,
  `ContinuousMap.topologicalDensity_le_aleph_one_of_not_exists_semibiorthogonal`,
  `ContinuousMap.topologicalWeight_le_aleph_one_of_not_exists_semibiorthogonal`,
  `StoneSpectrum.exists_omega_one_isSemibiorthogonal_of_aleph_one_lt_mk`.

## References

- S. Todorčević, *Biorthogonal systems and quotient spaces via Baire category methods*,
  *Math. Ann.* **335** (2006), no. 3, 687–715, DOI: `10.1007/s00208-006-0762-7`.
- S. Todorčević, *Partition Problems in Topology*, Contemporary Mathematics **84**,
  Amer. Math. Soc., Providence, RI, 1989, DOI: `10.1090/conm/084`.
- P. Hájek, V. Montesinos Santalucía, J. Vanderwerff, and V. Zizler, *Biorthogonal Systems in
  Banach Spaces*, CMS Books in Mathematics, Springer, New York, 2008, Chapter 4,
  DOI: `10.1007/978-0-387-68915-9`.
- M. Foreman, M. Magidor, and S. Shelah, *Martin's Maximum, saturated ideals, and non-regular
  ultrafilters. Part I*, *Ann. of Math.* (2) **127** (1988), no. 1, 1–47,
  DOI: `10.2307/1971415`.
- K. Kunen, *A compact L-space under CH*, *Topology Appl.* **12** (1981), no. 3, 283–287,
  DOI: `10.1016/0166-8641(81)90006-7`.
- K. Kunen, *Set Theory: An Introduction to Independence Proofs*, Studies in Logic and the
  Foundations of Mathematics **102**, North-Holland, Amsterdam, 1980,
  DOI: `10.1016/S0049-237X(08)X7037-5`.
-/

public section

open Cardinal Set TopologicalSpace

universe u v

/-! ### Private Helpers (under standard Lean axioms) -/

section PrivateHelpers

private lemma card_Iio_omega_one :
    #(Set.Iio (Ordinal.omega 1 : Ordinal.{u})) = Cardinal.aleph 1 := by
  rw [Ordinal.cardinalMk_Iio, Ordinal.card_omega, Cardinal.lift_aleph, Ordinal.lift_one]

private lemma card_Iio_omega_two :
    #(Set.Iio (Ordinal.omega 2 : Ordinal.{u})) = Cardinal.aleph 2 := by
  rw [Ordinal.cardinalMk_Iio, Ordinal.card_omega, Cardinal.lift_aleph, Ordinal.lift_ofNat]

private lemma not_countable_Iio_omega_one :
    ¬ Countable (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) := fun hcnt ↦
  not_le_of_gt Cardinal.aleph0_lt_aleph_one
    (card_Iio_omega_one.{u} ▸ Cardinal.mk_le_aleph0_iff.mpr hcnt)

private lemma infinite_Iio_omega_one :
    Infinite (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :=
  Cardinal.infinite_iff.mpr ((Cardinal.aleph0_le_aleph 1).trans_eq card_Iio_omega_one.symm)

private lemma infinite_Iio_omega_two :
    Infinite (Set.Iio (Ordinal.omega 2 : Ordinal.{u})) :=
  Cardinal.infinite_iff.mpr ((Cardinal.aleph0_le_aleph 2).trans_eq card_Iio_omega_two.symm)

private lemma exists_type_u_uncountable_strictMono_Iio_omega_one :
    ∃ (Ω : Type u) (_ : LinearOrder Ω) (e : Ω → Set.Iio (Ordinal.omega 1 : Ordinal.{u})),
      ¬ Countable Ω ∧ StrictMono e := by
  let Ω := (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType
  have hmk : #Ω = Cardinal.aleph 1 := Cardinal.mk_ord_toType (Cardinal.aleph 1 : Cardinal.{u})
  have hunc : ¬ Countable Ω := fun hcnt ↦
    not_le_of_gt Cardinal.aleph0_lt_aleph_one (hmk ▸ Cardinal.mk_le_aleph0_iff.mpr hcnt)
  let r : Ω → Ω → Prop := (· < ·)
  have htype : Ordinal.type r = Ordinal.omega 1 := by
    rw [Ordinal.type_toType, Cardinal.ord_aleph]
  let e : Ω → Set.Iio (Ordinal.omega 1 : Ordinal.{u}) := fun a ↦
    ⟨Ordinal.typein r a, htype ▸ Ordinal.typein_lt_type r a⟩
  exact ⟨Ω, inferInstance, e, hunc, fun _ _ hab ↦
    Subtype.mk_lt_mk.mpr ((Ordinal.typein_lt_typein r).mpr hab)⟩

private lemma exists_isAuerbach_lp_top (Γ : Type*) :
    ∃ (x : Γ → lp (fun _ : Γ ↦ ℝ) ⊤) (f : Γ → StrongDual ℝ (lp (fun _ : Γ ↦ ℝ) ⊤)),
      NormedSpace.IsAuerbach x f := by
  let x : Γ → lp (fun _ : Γ ↦ ℝ) ⊤ := fun γ ↦
    @lp.single Γ (fun _ ↦ ℝ) _ (Classical.typeDecidableEq Γ) ⊤ γ (1 : ℝ)
  let f : Γ → StrongDual ℝ (lp (fun _ : Γ ↦ ℝ) ⊤) := NormedSpace.lpInftyEvalCLM
  have hx_self : ∀ γ : Γ, x γ γ = 1 := fun γ ↦
    @lp.single_apply_self Γ (fun _ ↦ ℝ) _ (Classical.typeDecidableEq Γ) ⊤ γ (1 : ℝ)
  have hx_ne : ∀ {γ δ : Γ}, δ ≠ γ → x γ δ = 0 := fun h ↦
    @lp.single_apply_ne Γ (fun _ ↦ ℝ) _ (Classical.typeDecidableEq Γ) ⊤ _ (1 : ℝ) _ h
  have hx_norm : ∀ γ : Γ, ‖x γ‖ = 1 := fun γ ↦ le_antisymm
    (lp.norm_le_of_forall_le zero_le_one fun δ ↦ by
      by_cases h : δ = γ
      · subst h; rw [hx_self, norm_one]
      · rw [hx_ne h, norm_zero]; exact zero_le_one)
    (calc (1 : ℝ) = ‖(1 : ℝ)‖ := norm_one.symm
      _ = ‖x γ γ‖ := by rw [hx_self]
      _ ≤ ‖x γ‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (x γ) γ)
  have hbio : NormedSpace.IsBiorthogonal x f :=
    NormedSpace.isBiorthogonal_iff.mpr
      ⟨fun γ ↦ by rw [NormedSpace.lpInftyEvalCLM_apply]; exact hx_self γ,
        fun _ _ hij ↦ by rw [NormedSpace.lpInftyEvalCLM_apply]; exact hx_ne hij⟩
  have hf_norm : ∀ γ : Γ, ‖f γ‖ = 1 := fun γ ↦ le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul, NormedSpace.lpInftyEvalCLM_apply]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero v γ)
    (by have h1 := hbio.one_le_norm_mul_norm γ; rwa [hx_norm γ, mul_one] at h1)
  exact ⟨x, f, NormedSpace.isAuerbach_iff.mpr ⟨hbio, hx_norm, hf_norm⟩⟩

private lemma discreteTopology_range_onePoint_coe {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] :
    DiscreteTopology (Set.range (fun a : α ↦ (a : OnePoint α))) := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨_, a, rfl⟩
  have hopen : IsOpen ({(a : OnePoint α)} : Set (OnePoint α)) := by
    rw [OnePoint.isOpen_iff_of_notMem (by simp [OnePoint.infty_ne_coe])]
    exact isOpen_discrete _
  have hpre :
      (Subtype.val : Set.range (fun a : α ↦ (a : OnePoint α)) → OnePoint α) ⁻¹'
        {(a : OnePoint α)} = {⟨(a : OnePoint α), ⟨a, rfl⟩⟩} := by
    ext ⟨y, b, rfl⟩; simp [Subtype.ext_iff]
  rw [← hpre]
  exact hopen.preimage continuous_subtype_val

private lemma exists_omega_one_isAuerbach_onePoint_discrete
    [TopologicalSpace (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))]
    [DiscreteTopology (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))] :
    let K := OnePoint (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))
    ∃ x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ),
      NormedSpace.IsAuerbach x (fun α ↦ ContinuousMap.evalCLM ℝ (α : K)) := by
  intro K
  let α₁ := Set.Iio (Ordinal.omega 1 : Ordinal.{u})
  let D : Set K := Set.range (fun a : α₁ ↦ (a : K))
  have : DiscreteTopology D := discreteTopology_range_onePoint_coe
  obtain ⟨g, -, -, hA⟩ := ContinuousMap.exists_isAuerbach_evalCLM_of_discreteTopology (D := D)
  let e : α₁ → D := fun a ↦ ⟨(a : K), ⟨a, rfl⟩⟩
  have he_inj : Function.Injective e := fun _ _ h ↦
    OnePoint.coe_injective (congrArg Subtype.val h)
  have hA' := NormedSpace.isAuerbach_iff.mp hA
  exact ⟨g ∘ e, NormedSpace.isAuerbach_iff.mpr
    ⟨hA.isBiorthogonal.comp_injective he_inj, fun a ↦ hA'.2.1 (e a), fun a ↦ hA'.2.2 (e a)⟩⟩

private lemma topologicalWeight_onePoint_discrete {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] [Infinite α] :
    TopologicalSpace.topologicalWeight (OnePoint α) = #α := by
  let coeMap : α → OnePoint α := fun a ↦ (a : OnePoint α)
  refine le_antisymm ?_ ?_
  · let ℬ₁ : Set (Set (OnePoint α)) := Set.range fun a : α ↦ ({(a : OnePoint α)} : Set (OnePoint α))
    let ℬ₂ : Set (Set (OnePoint α)) := Set.range fun F : Finset α ↦ (coeMap '' (F : Set α))ᶜ
    have hbasis : IsTopologicalBasis (ℬ₁ ∪ ℬ₂) := by
      refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro U (⟨a, rfl⟩ | ⟨F, rfl⟩)
        · rw [OnePoint.isOpen_iff_of_notMem (by simp [OnePoint.infty_ne_coe])]
          exact isOpen_discrete _
        · exact (F.finite_toSet.image coeMap).isClosed.isOpen_compl
      · intro p U hpU hUopen
        cases p with
        | coe a =>
          exact ⟨{(a : OnePoint α)}, Or.inl ⟨a, rfl⟩, Set.mem_singleton _,
            Set.singleton_subset_iff.mpr hpU⟩
        | infty =>
          have hfin : (coeMap ⁻¹' U : Set α)ᶜ.Finite :=
            isCompact_iff_finite.mp ((OnePoint.isOpen_iff_of_mem hpU).mp hUopen).2
          classical
          let F : Finset α := hfin.toFinset
          refine ⟨(coeMap '' (F : Set α))ᶜ, Or.inr ⟨F, rfl⟩,
            fun ⟨a, _, ha⟩ ↦ OnePoint.coe_ne_infty a ha, fun q hq ↦ ?_⟩
          cases q with
          | infty => exact hpU
          | coe a => by_contra haU; exact hq ⟨a, hfin.mem_toFinset.mpr haU, rfl⟩
    calc
      TopologicalSpace.topologicalWeight (OnePoint α) ≤ #(ℬ₁ ∪ ℬ₂ : Set (Set (OnePoint α))) :=
        topologicalWeight_le_card_of_isTopologicalBasis hbasis
      _ ≤ #ℬ₁ + #ℬ₂ := Cardinal.mk_union_le _ _
      _ ≤ #α + #(Finset α) := add_le_add Cardinal.mk_range_le Cardinal.mk_range_le
      _ = #α + #α := by rw [Cardinal.mk_finset_of_infinite α]
      _ = #α := Cardinal.add_eq_self (Cardinal.aleph0_le_mk α)
  · obtain ⟨B, hB_basis, hB_card⟩ :=
      exists_isTopologicalBasis_card_eq_topologicalWeight (OnePoint α)
    rw [← hB_card]
    have hsing_mem : ∀ a : α, ({(a : OnePoint α)} : Set (OnePoint α)) ∈ B := fun a ↦ by
      have hopen : IsOpen ({(a : OnePoint α)} : Set (OnePoint α)) := by
        rw [OnePoint.isOpen_iff_of_notMem (by simp [OnePoint.infty_ne_coe])]
        exact isOpen_discrete _
      obtain ⟨U, hUB, haU, hUsub⟩ :=
        hB_basis.exists_subset_of_mem_open (Set.mem_singleton (a : OnePoint α)) hopen
      exact (Set.Subset.antisymm hUsub (Set.singleton_subset_iff.mpr haU)) ▸ hUB
    refine Cardinal.mk_le_of_injective
      (f := fun a : α ↦ (⟨{(a : OnePoint α)}, hsing_mem a⟩ : B)) fun _ _ h ↦
      OnePoint.coe_injective (Set.singleton_injective (congrArg Subtype.val h))

private lemma separableSpace_continuousMap_of_secondCountable {K : Type u} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [SecondCountableTopology K] :
    TopologicalSpace.SeparableSpace C(K, ℝ) := by
  by_cases hinf : Infinite K
  · rw [separableSpace_iff_topologicalDensity_le_aleph0,
      ContinuousMap.topologicalDensity_eq_topologicalWeight K]
    obtain ⟨B, hB_cnt, -, hB_basis⟩ := exists_countable_basis K
    exact (topologicalWeight_le_card_of_isTopologicalBasis hB_basis).trans
      (Cardinal.le_aleph0_iff_set_countable.mpr hB_cnt)
  · rw [not_infinite_iff_finite] at hinf
    let _ : Fintype K := Fintype.ofFinite K
    have hisom : Isometry (fun f : C(K, ℝ) ↦ (f : K → ℝ)) := by
      refine Isometry.of_dist_eq fun f g ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, Pi.norm_def, ContinuousMap.norm_eq_iSup_norm]
      by_cases hne : Nonempty K
      · refine le_antisymm ?_ ?_
        · obtain ⟨x₀, -, hx₀⟩ := Finset.exists_mem_eq_sup _ (Finset.univ_nonempty (α := K))
            (fun y : K ↦ ‖(f : K → ℝ) y - g y‖₊)
          change ((Finset.univ.sup fun y : K ↦ ‖(f : K → ℝ) y - g y‖₊ : NNReal) : ℝ) ≤
            ⨆ x : K, ‖(f - g) x‖
          rw [hx₀]
          exact le_ciSup (Set.finite_range fun x : K ↦ ‖(f - g) x‖).bddAbove x₀
        · refine ciSup_le fun x ↦ ?_
          change ((‖(f : K → ℝ) x - g x‖₊ : NNReal) : ℝ) ≤
            ((Finset.univ.sup fun y : K ↦ ‖(f : K → ℝ) y - g y‖₊ : NNReal) : ℝ)
          exact_mod_cast
            Finset.le_sup (f := fun y : K ↦ ‖(f : K → ℝ) y - g y‖₊) (Finset.mem_univ x)
      · rw [not_nonempty_iff] at hne
        simp [Finset.univ_eq_empty]
    have : SecondCountableTopology C(K, ℝ) := hisom.isEmbedding.secondCountableTopology
    exact inferInstance

private lemma infinite_of_aleph0_lt_topologicalWeight {K : Type u} [TopologicalSpace K]
    (h : Cardinal.aleph0 < TopologicalSpace.topologicalWeight K) : Infinite K := by
  by_contra hnot
  rw [not_infinite_iff_finite] at hnot
  have : Countable (Set (Set K)) := inferInstance
  exact not_secondCountableTopology_of_aleph0_lt_topologicalWeight h
    (isTopologicalBasis_opens.secondCountableTopology (Set.to_countable _))

end PrivateHelpers

/-! ### 1. Base-Case Witnesses and Hypothesis-Sharpness Counterexamples (in Lean with standard
axioms) -/

section StandardAxiomsWitnesses

namespace ContinuousMap

/-- Base-case witness (under standard Lean axioms) for Kunen's `CH` compactum theorem: on the
discrete space
`Set.Iio (Ordinal.omega 1 : Ordinal.{u})`, the one-point compactification `OnePoint (Set.Iio ω₁)`
is unconditionally in ZFC (formalized under standard Lean axioms) a compact Hausdorff scattered
space of topological weight `ℵ₁` and
cardinality `ℵ₁` whose function space `C(K, ℝ)` admits an `ω₁`-indexed semibiorthogonal (in fact
Auerbach) system with Dirac evaluation functionals. -/
theorem exists_compact_t2_scattered_omega_one_semibiorthogonal_base
    [TopologicalSpace (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))]
    [DiscreteTopology (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))] :
    let K := OnePoint (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))
    CompactSpace K ∧ T2Space K ∧ TopologicalSpace.IsScatteredSpace K ∧
      TopologicalSpace.topologicalWeight K = Cardinal.aleph 1 ∧ #K = Cardinal.aleph 1 ∧
      ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ))
        (t : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → K),
        NormedSpace.IsSemibiorthogonal x (fun α ↦ ContinuousMap.evalCLM ℝ (t α)) := by
  intro K
  have : Infinite (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) := infinite_Iio_omega_one
  have hw : TopologicalSpace.topologicalWeight K = Cardinal.aleph 1 := by
    rw [topologicalWeight_onePoint_discrete, card_Iio_omega_one]
  have hmk : #K = Cardinal.aleph 1 := by
    change #(Option (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))) = Cardinal.aleph 1
    rw [Cardinal.mk_option, card_Iio_omega_one, Cardinal.add_one_eq (Cardinal.aleph0_le_aleph 1)]
  obtain ⟨x, hA⟩ := exists_omega_one_isAuerbach_onePoint_discrete.{u}
  exact ⟨inferInstance, inferInstance,
    TopologicalSpace.isScatteredSpace_onePoint_of_discreteTopology, hw, hmk,
    ⟨x, fun α ↦ (α : K), hA.isBiorthogonal.isSemibiorthogonal⟩⟩

/-- Base-case witness (under standard Lean axioms) for Kunen's `CH` compactum theorem:
`lp (fun _ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ↦ ℝ) ⊤` is unconditionally in ZFC
(formalized under standard Lean axioms) a
nonseparable real Banach space admitting an `ω₁`-indexed half-biorthogonal (and Auerbach)
system. -/
theorem exists_nonseparable_omega_one_halfBiorthogonal_base :
    let E := lp (fun _ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ↦ ℝ) ⊤
    CompleteSpace E ∧ ¬ TopologicalSpace.SeparableSpace E ∧
      ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → E)
        (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ E),
        NormedSpace.IsHalfBiorthogonal x f ∧ NormedSpace.IsAuerbach x f := by
  intro E
  obtain ⟨x, f, hA⟩ := exists_isAuerbach_lp_top (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))
  exact ⟨inferInstance, hA.isBiorthogonal.not_separableSpace_of_uncountable
    not_countable_Iio_omega_one, ⟨x, f, hA.isBiorthogonal.isHalfBiorthogonal, hA⟩⟩

/-- Under standard Lean axioms, hypothesis-sharpness witness for Kunen's `CH` compactum theorem:
every
second-countable space and in particular `[0, 1] ⊆ ℝ` fail `IsKunenCompactum`, and `MA(ℵ₁)`
refutes `CH` so the `CH` hypothesis is incompatible with `MA(ℵ₁)`. -/
theorem not_isKunenCompactum_secondCountable_and_unitInterval :
    (∀ (K : Type u) [TopologicalSpace K] [SecondCountableTopology K], ¬ IsKunenCompactum K) ∧
      ¬ IsKunenCompactum (Set.Icc (0 : ℝ) 1) ∧
      (Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}) →
        ¬ Cardinal.ContinuumHypothesis) :=
  ⟨fun _ _ _ ↦ not_isKunenCompactum_of_secondCountable,
    not_isKunenCompactum_unitInterval, Cardinal.MartinsAxiom.not_continuumHypothesis⟩

end ContinuousMap

namespace BooleanAlgebra

/-- Base-case witness (under standard Lean axioms) for Todorcevic's `MA(ℵ₁)` Boolean irredundance
theorem: the
uncountable power-set Boolean algebra `Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))` admits both
an `ω₁`-indexed irredundant family and a `(1, 2)`-bounded `ω₁`-indexed continuous biorthogonal
system in `C(StoneSpectrum _, ℝ)` unconditionally in ZFC (formalized in Lean with standard
axioms). -/
theorem exists_uncountable_isIrredundant_and_stone_biorthogonal_base :
    let B := Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))
    Uncountable B ∧
      (∃ a : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → B, IsIrredundant a) ∧
      ∃ (g : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(StoneSpectrum B, ℝ))
        (φ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ C(StoneSpectrum B, ℝ)),
        NormedSpace.IsBoundedBiorthogonal 1 2 g φ := by
  intro B
  obtain ⟨a, ha⟩ := exists_omega_one_isIrredundant_set_omega_one.{u}
  have hunc : Uncountable B := not_countable_iff.mp fun _ ↦
    not_countable_Iio_omega_one ha.countable_of_countable
  exact ⟨hunc, ⟨a, ha⟩, StoneSpectrum.exists_omega_one_isBoundedBiorthogonal_set_omega_one.{u}⟩

/-- Under standard Lean axioms, finite `[Nontrivial]` base-case witness for
`BooleanAlgebra.IsIrredundant`:
`Set (Fin 3)` is nontrivial and admits an irredundant pair. -/
theorem exists_finite_isIrredundant_base :
    Nontrivial (Set (Fin 3)) ∧ ∃ a : Fin 2 → Set (Fin 3), IsIrredundant a :=
  ⟨inferInstance, exists_isIrredundant_set_fin_three⟩

/-- Under standard Lean axioms, hypothesis-sharpness witness for Todorcevic's `MA(ℵ₁)` Boolean
irredundance theorem:
the uncountability assumption `[Uncountable B]` cannot be dropped, since no countable Boolean
algebra `B` (and concretely `Set (Fin 2)`) admits an `ω₁`-indexed irredundant family. -/
theorem not_exists_omega_one_isIrredundant_countable_sharpness :
    (∀ (B : Type u) [BooleanAlgebra B] [Countable B],
      ¬ ∃ a : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → B, IsIrredundant a) ∧
      ¬ ∃ a : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Set (Fin 2), IsIrredundant a :=
  ⟨fun _ _ _ ↦ not_exists_omega_one_isIrredundant_of_countable,
    not_exists_omega_one_isIrredundant_set_fin_two⟩

end BooleanAlgebra

namespace NormedSpace

/-- Base-case witness (under standard Lean axioms) for Todorcevic's `MM` Banach biorthogonal
theorem: `lp (fun _ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ↦ ℝ) ⊤` is unconditionally in ZFC
(formalized under standard Lean axioms) a
nonseparable real Banach space admitting an `ω₁`-indexed Auerbach (hence biorthogonal) system. -/
theorem exists_nonseparable_banach_omega_one_isBiorthogonal_base :
    let X := lp (fun _ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ↦ ℝ) ⊤
    CompleteSpace X ∧ ¬ TopologicalSpace.SeparableSpace X ∧
      ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → X)
        (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ X),
        IsAuerbach x f ∧ IsBiorthogonal x f := by
  intro X
  obtain ⟨x, f, hA⟩ := exists_isAuerbach_lp_top (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))
  exact ⟨inferInstance, hA.isBiorthogonal.not_separableSpace_of_uncountable
    not_countable_Iio_omega_one, ⟨x, f, hA, hA.isBiorthogonal⟩⟩

/-- Base-case witness (under standard Lean axioms) for Todorcevic's `MM` Banach biorthogonal
theorem: `C(OnePoint (Set.Iio (Ordinal.omega 1 : Ordinal.{u})), ℝ)` (with discrete topology on
`Set.Iio ω₁`) is unconditionally in ZFC (formalized under standard Lean axioms) a nonseparable
real `C(K, ℝ)` Banach space admitting an `ω₁`-indexed
Auerbach (hence biorthogonal) system. -/
theorem exists_compact_continuousMap_omega_one_isBiorthogonal_base
    [TopologicalSpace (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))]
    [DiscreteTopology (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))] :
    let K := OnePoint (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))
    CompleteSpace C(K, ℝ) ∧ ¬ TopologicalSpace.SeparableSpace C(K, ℝ) ∧
      ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ))
        (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ C(K, ℝ)),
        IsAuerbach x f ∧ IsBiorthogonal x f := by
  intro K
  obtain ⟨x, hA⟩ := exists_omega_one_isAuerbach_onePoint_discrete.{u}
  exact ⟨inferInstance, hA.isBiorthogonal.not_separableSpace_of_uncountable
    not_countable_Iio_omega_one,
    ⟨x, fun α ↦ ContinuousMap.evalCLM ℝ (α : K), hA, hA.isBiorthogonal⟩⟩

/-- Under standard Lean axioms, hypothesis-sharpness witness for Todorcevic's `MM` Banach
biorthogonal theorem: the
nonseparability hypothesis `¬ SeparableSpace X` cannot be dropped, since no separable real normed
space (and concretely neither `ℝ` nor `C([0, 1], ℝ)`) admits an `ω₁`-indexed continuous
biorthogonal system. -/
theorem not_exists_omega_one_isBiorthogonal_of_separable_sharpness :
    (∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [TopologicalSpace.SeparableSpace X],
      ¬ ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → X)
        (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ X),
        IsBiorthogonal x f) ∧
    (¬ ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → ℝ)
        (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ ℝ),
        IsBiorthogonal x f) ∧
    (¬ ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(Set.Icc (0 : ℝ) 1, ℝ))
        (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ)),
        IsBiorthogonal x f) :=
  ⟨fun _ _ _ _ ⟨_, _, hbi⟩ ↦ not_countable_Iio_omega_one hbi.countable_of_separableSpace,
    fun ⟨_, _, hbi⟩ ↦ not_countable_Iio_omega_one hbi.countable_of_separableSpace,
    fun ⟨x, f, hbi⟩ ↦ ContinuousMap.not_exists_omega_one_isSemibiorthogonal_unitInterval
      ⟨x, f, hbi.isSemibiorthogonal⟩⟩

end NormedSpace

namespace ContinuousMap

/-- Base-case witness (under standard Lean axioms) for Todorcevic's ZFC `d(C(K, ℝ)) > ℵ₁`
semibiorthogonal theorem:
on the discrete space `Set.Iio (Ordinal.omega 2 : Ordinal.{u})`, the one-point compactification
`K = OnePoint (Set.Iio ω₂)` satisfies `ℵ₁ < d(C(K, ℝ))` and admits an `ω₁`-indexed
semibiorthogonal system in `C(K, ℝ)` unconditionally in ZFC (formalized in Lean with standard
axioms). -/
theorem exists_compact_density_gt_aleph_one_semibiorthogonal_base
    [TopologicalSpace (Set.Iio (Ordinal.omega 2 : Ordinal.{u}))]
    [DiscreteTopology (Set.Iio (Ordinal.omega 2 : Ordinal.{u}))] :
    let K := OnePoint (Set.Iio (Ordinal.omega 2 : Ordinal.{u}))
    Cardinal.aleph 1 < TopologicalSpace.topologicalDensity C(K, ℝ) ∧
      ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ))
        (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ C(K, ℝ)),
        NormedSpace.IsSemibiorthogonal x f := by
  intro K
  obtain ⟨x, t, hsemi⟩ := exists_omega_one_isSemibiorthogonal_onePoint_omega_two.{u}
  exact ⟨aleph_one_lt_topologicalDensity_onePoint_omega_two.{u},
    ⟨x, fun α ↦ ContinuousMap.evalCLM ℝ (t α), hsemi⟩⟩

/-- Base-case witness (under standard Lean axioms) for Todorcevic's ZFC `d(C(K, ℝ)) > ℵ₁`
semibiorthogonal theorem:
the Stone space `StoneSpectrum (Set (Set.Iio (Ordinal.omega 2 : Ordinal.{u})))` satisfies
`ℵ₁ < d(C(K, ℝ))` and admits an `ω₁`-indexed semibiorthogonal (in fact biorthogonal) system in
`C(K, ℝ)` unconditionally in ZFC (formalized under standard Lean axioms). -/
theorem exists_stoneSpectrum_density_gt_aleph_one_semibiorthogonal_base :
    let α₂ := Set.Iio (Ordinal.omega 2 : Ordinal.{u})
    let K := StoneSpectrum (Set α₂)
    Cardinal.aleph 1 < TopologicalSpace.topologicalDensity C(K, ℝ) ∧
      ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ))
        (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ C(K, ℝ)),
        NormedSpace.IsSemibiorthogonal x f := by
  intro α₂ K
  have : Infinite α₂ := infinite_Iio_omega_two
  have hcard_lt : (Cardinal.aleph 1 : Cardinal.{u + 1}) < #(Set α₂) :=
    (Cardinal.aleph_lt_aleph.mpr (by norm_num : (1 : Ordinal) < 2)).trans
      (card_Iio_omega_two.{u} ▸ (Cardinal.mk_set (α := α₂) ▸ Cardinal.cantor #α₂))
  have : Infinite (Set α₂) :=
    Cardinal.infinite_iff.mpr ((Cardinal.aleph0_le_aleph 1).trans hcard_lt.le)
  have hw : TopologicalSpace.topologicalWeight K = #(Set α₂) :=
    StoneSpectrum.topologicalWeight_eq_mk (Set α₂)
  have : Infinite K :=
    infinite_of_aleph0_lt_topologicalWeight (hw.symm ▸ Cardinal.aleph0_lt_aleph_one.trans hcard_lt)
  have hd : Cardinal.aleph 1 < TopologicalSpace.topologicalDensity C(K, ℝ) := by
    rw [topologicalDensity_eq_topologicalWeight K, hw]; exact hcard_lt
  have hω12 : (Ordinal.omega 1 : Ordinal.{u}) < Ordinal.omega 2 :=
    Ordinal.omega_lt_omega.mpr (by norm_num)
  let emb : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → α₂ := fun γ ↦ ⟨γ.1, γ.2.trans hω12⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : α₂ → Ordinal.{u}) h)
  have hirr : BooleanAlgebra.IsIrredundant (fun γ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ↦
      ({emb γ} : Set α₂)) :=
    (BooleanAlgebra.isIrredundant_singleton (α := α₂)).comp_injective hemb_inj
  obtain ⟨x, y, -, -, -, hbi⟩ := hirr.exists_nice_biorthogonal_stoneSpectrum
  exact ⟨hd, ⟨fun γ ↦ StoneSpectrum.clopenIndicator ({emb γ} : Set α₂),
    fun γ ↦ ContinuousMap.evalCLM ℝ (x γ) - ContinuousMap.evalCLM ℝ (y γ),
    hbi.isSemibiorthogonal⟩⟩

/-- Under standard Lean axioms, hypothesis-sharpness witness for Todorcevic's ZFC `d(C(K, ℝ)) >
ℵ₁` semibiorthogonal
theorem: on `[0, 1] ⊆ ℝ`, `d(C([0, 1], ℝ)) ≤ ℵ₀ ≤ ℵ₁` and no `ω₁`-indexed semibiorthogonal system
exists in `C([0, 1], ℝ)`. -/
theorem not_exists_omega_one_isSemibiorthogonal_density_le_aleph_one_sharpness :
    TopologicalSpace.topologicalDensity C(Set.Icc (0 : ℝ) 1, ℝ) ≤ Cardinal.aleph0 ∧
      TopologicalSpace.topologicalDensity C(Set.Icc (0 : ℝ) 1, ℝ) ≤ Cardinal.aleph 1 ∧
      ¬ ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(Set.Icc (0 : ℝ) 1, ℝ))
        (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ)),
        NormedSpace.IsSemibiorthogonal x f :=
  ⟨topologicalDensity_continuousMap_unitInterval_le_aleph0,
    topologicalDensity_continuousMap_unitInterval_le_aleph0.trans (Cardinal.aleph0_le_aleph 1),
    not_exists_omega_one_isSemibiorthogonal_unitInterval⟩

end ContinuousMap

end StandardAxiomsWitnesses

/-! ### 2. Canonical Pillar Theorems -/

section MegatheoremPillars

/-- **Kunen's `CH` Scattered Compact Strong S-Space Theorem** (K. Kunen, *A compact L-space under
CH*, *Topology Appl.* **12** (1981), no. 3, 283–287, DOI: `10.1016/0166-8641(81)90006-7`; see also
P. Hájek, V. Montesinos Santalucía, J. Vanderwerff, and V. Zizler, *Biorthogonal Systems in Banach
Spaces*, CMS Books in Mathematics, Springer, New York, 2008, Chapter 4,
DOI: `10.1007/978-0-387-68915-9`; `\label{thm:bbc-fs-kunen-ch-compactum}`): under the Continuum
Hypothesis (`CH`), there exists a Kunen compactum `K : Type u`, i.e. a compact Hausdorff scattered
space of weight and cardinality `ℵ₁` whose Dirac evaluations have norm-dense real linear span in
`StrongDual ℝ C(K, ℝ)`, all of whose finite powers `Fin n → K` are hereditarily separable, and
whose function space `C(K, ℝ)` admits an `ω₁`-indexed semibiorthogonal system with Dirac
functionals (proved under standard Lean axioms). -/
theorem ContinuousMap.kunen_exists_isKunenCompactum_of_ch
    (hch : Cardinal.ContinuumHypothesis) :
    ∃ (K : Type u) (hT : TopologicalSpace K), @ContinuousMap.IsKunenCompactum K hT :=
  ContinuousMap.exists_isKunenCompactum_of_ch.{u} hch

private lemma BooleanAlgebra.exists_omega_one_isIrredundant_of_isFreeSequence_pi
    {B : Type u} [BooleanAlgebra B] {n : ℕ}
    {w : (Ordinal.omega 1 : Ordinal.{u}).ToType → Fin n → StoneSpectrum B × StoneSpectrum B}
    (hw : TopologicalSpace.IsFreeSequence w) :
    ∃ a : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → B, BooleanAlgebra.IsIrredundant a := by
  have hnot_ct_K : ¬ TopologicalSpace.IsCountablyTight (StoneSpectrum B) := fun hK ↦
    hw.not_isCountablyTight ((hK.prod hK).pi_fin n)
  obtain ⟨v, hv⟩ :=
    TopologicalSpace.exists_omega_one_isFreeSequence_of_not_isCountablyTight.{u} hnot_ct_K
  exact StoneSpectrum.exists_omega_one_isIrredundant_of_isFreeSequence hv

/-- **Todorčević's `MA(ℵ₁)` Boolean Algebra Irredundance Theorem** (S. Todorčević, *Partition
Problems in Topology*, Contemporary Mathematics **84**, Amer. Math. Soc., Providence, RI, 1989,
DOI: `10.1090/conm/084`; S. Todorčević, *Biorthogonal systems and quotient spaces via Baire
category methods*, *Math. Ann.* **335** (2006), no. 3, 687–715, DOI: `10.1007/s00208-006-0762-7`;
see also P. Hájek, V. Montesinos Santalucía, J. Vanderwerff, and V. Zizler, *Biorthogonal Systems
in Banach Spaces*, CMS Books in Mathematics, Springer, New York, 2008, Chapter 4,
DOI: `10.1007/978-0-387-68915-9`; `\label{thm:bbc-fs-todorcevic-ma-boolean-irredundance}`): under
Martin's Axiom at `ℵ₁` (`MA(ℵ₁)`), every uncountable Boolean algebra `B : Type u` admits an
`ω₁`-indexed irredundant family (proved under standard Lean axioms). -/
theorem BooleanAlgebra.todorcevic_exists_omega_one_isIrredundant_of_ma_aleph_one
    (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (B : Type u) [BooleanAlgebra B] [Uncountable B] :
    ∃ a : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → B, BooleanAlgebra.IsIrredundant a := by
  rcases BooleanAlgebra.exists_omega_one_isIrredundant_or_isFreeSequence_pi_of_ma_aleph_one hma B
    with h | ⟨_, _, hw⟩
  · exact h
  · exact BooleanAlgebra.exists_omega_one_isIrredundant_of_isFreeSequence_pi hw

/-- **Todorčević's `MM` Nonseparable Banach Space Biorthogonal Theorem** (S. Todorčević,
*Biorthogonal systems and quotient spaces via Baire category methods*, *Math. Ann.* **335** (2006),
no. 3, 687–715, DOI: `10.1007/s00208-006-0762-7`; see also P. Hájek, V. Montesinos Santalucía,
J. Vanderwerff, and V. Zizler, *Biorthogonal Systems in Banach Spaces*, CMS Books in Mathematics,
Springer, New York, 2008, Chapter 4, DOI: `10.1007/978-0-387-68915-9`; and M. Foreman, M. Magidor,
and S. Shelah, *Martin's Maximum, saturated ideals, and non-regular ultrafilters. Part I*,
*Ann. of Math.* (2) **127** (1988), no. 1, 1–47, DOI: `10.2307/1971415`;
`\label{thm:bbc-fs-todorcevic-mm-banach-biorthogonal}`): under Martin's Maximum (`MM`), every
nonseparable real Banach space `X : Type u` admits an `ω₁`-indexed continuous biorthogonal
system. -/
megatheorem NormedSpace.todorcevic_exists_omega_one_isBiorthogonal_of_mm
    (hmm : Forcing.MartinsMaximum.{u})
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hns : ¬ TopologicalSpace.SeparableSpace X) :
    ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → X)
      (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ X),
      NormedSpace.IsBiorthogonal x f

/-- **Todorčević's ZFC Semibiorthogonal Density Theorem** (S. Todorčević, *Biorthogonal systems
and quotient spaces via Baire category methods*, *Math. Ann.* **335** (2006), no. 3, 687–715,
DOI: `10.1007/s00208-006-0762-7`; see also P. Hájek, V. Montesinos Santalucía, J. Vanderwerff,
and V. Zizler, *Biorthogonal Systems in Banach Spaces*, CMS Books in Mathematics, Springer, New
York, 2008, Chapter 4, DOI: `10.1007/978-0-387-68915-9`;
`\label{thm:bbc-fs-todorcevic-zfc-semibiorthogonal-density}`): unconditionally in ZFC (proved
under standard Lean axioms), for every compact Hausdorff space `K : Type u` whose function space
satisfies `ℵ₁ < d(C(K, ℝ))`, `C(K, ℝ)` admits an `ω₁`-indexed semibiorthogonal system. -/
theorem ContinuousMap.todorcevic_exists_omega_one_isSemibiorthogonal_of_aleph_one_lt_density
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (hd : Cardinal.aleph 1 < TopologicalSpace.topologicalDensity C(K, ℝ)) :
    ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ))
      (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ C(K, ℝ)),
      NormedSpace.IsSemibiorthogonal x f :=
  ContinuousMap.exists_omega_one_isSemibiorthogonal_of_aleph_one_lt_density K hd

end MegatheoremPillars

/-! ### 3. Corollaries -/

section MegatheoremCorollaries

/-! #### 3A. Corollaries of Kunen's `CH` Theorem -/

namespace ContinuousMap

/-- Under `CH`, there exists a compact Hausdorff scattered nonmetrizable space `K : Type u` of
weight `ℵ₁` such that `C(K, ℝ)` and its strong dual both have density `ℵ₁`, `C(K, ℝ)` is
nonseparable, every finite power `Fin n → K` has hereditary density at most `ℵ₀`, every continuous
biorthogonal system in `C(K, ℝ)` is countable, and `C(K, ℝ)` admits an `ω₁`-indexed
semibiorthogonal system with Dirac evaluation functionals. -/
theorem exists_nonseparable_continuousMap_forall_isBiorthogonal_countable_of_ch
    (hch : Cardinal.ContinuumHypothesis) :
    ∃ (K : Type u) (hT : TopologicalSpace K) (hC : @CompactSpace K hT),
      T2Space K ∧ TopologicalSpace.IsScatteredSpace K ∧ ¬ TopologicalSpace.MetrizableSpace K ∧
      TopologicalSpace.topologicalWeight K = Cardinal.aleph 1 ∧
      TopologicalSpace.topologicalDensity C(K, ℝ) = Cardinal.aleph 1 ∧
      TopologicalSpace.topologicalDensity (StrongDual ℝ C(K, ℝ)) = Cardinal.aleph 1 ∧
      ¬ TopologicalSpace.SeparableSpace C(K, ℝ) ∧
      (∀ n : ℕ, TopologicalSpace.hereditaryDensity (Fin n → K) ≤ Cardinal.aleph0) ∧
      (∀ (ι : Type v) (g : ι → C(K, ℝ)) (φ : ι → StrongDual ℝ C(K, ℝ)),
        NormedSpace.IsBiorthogonal g φ → Countable ι) ∧
      ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ))
        (t : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → K),
        @NormedSpace.IsSemibiorthogonal C(K, ℝ) _
          (@ContinuousMap.instNormedAddCommGroup K hT hC ℝ _) _ _
          x (fun α ↦ ContinuousMap.evalCLM ℝ (t α)) := by
  obtain ⟨K, hT, hK⟩ := kunen_exists_isKunenCompactum_of_ch.{u} hch
  have : CompactSpace K := hK.compactSpace
  obtain ⟨x, t, hsemi⟩ := hK.exists_omega_one_isSemibiorthogonal
  exact ⟨K, hT, inferInstance, hK.t2Space, hK.isScatteredSpace, hK.not_metrizableSpace,
    hK.topologicalWeight_eq, hK.topologicalDensity_continuousMap, hK.topologicalDensity_strongDual,
    hK.not_separableSpace_continuousMap, hK.hereditaryDensity_pi_le_aleph0,
    fun _ _ _ hbi ↦ hK.countable_of_isBiorthogonal hbi, ⟨x, t, hsemi⟩⟩

/-- Under `CH`, the existence of an `ω₁`-indexed semibiorthogonal system in a nonseparable `C(K, ℝ)`
space does not imply the existence of an uncountable continuous biorthogonal system in
`C(K, ℝ)`. -/
theorem exists_continuousMap_semibiorthogonal_not_uncountable_biorthogonal_of_ch
    (hch : Cardinal.ContinuumHypothesis) :
    ∃ (K : Type u) (hT : TopologicalSpace K) (hC : @CompactSpace K hT),
      T2Space K ∧ ¬ TopologicalSpace.SeparableSpace C(K, ℝ) ∧
      (∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ))
        (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ C(K, ℝ)),
        @NormedSpace.IsSemibiorthogonal C(K, ℝ) _
          (@ContinuousMap.instNormedAddCommGroup K hT hC ℝ _) _ _ x f) ∧
      ¬ ∃ (ι : Type v) (g : ι → C(K, ℝ)) (φ : ι → StrongDual ℝ C(K, ℝ)),
        ¬ Countable ι ∧ NormedSpace.IsBiorthogonal g φ := by
  obtain ⟨K, hT, hK⟩ := kunen_exists_isKunenCompactum_of_ch.{u} hch
  have : CompactSpace K := hK.compactSpace
  obtain ⟨x, t, hsemi⟩ := hK.exists_omega_one_isSemibiorthogonal
  exact ⟨K, hT, inferInstance, hK.t2Space, hK.not_separableSpace_continuousMap,
    ⟨x, fun α ↦ ContinuousMap.evalCLM ℝ (t α), hsemi⟩,
    fun ⟨_, _, _, hunc, hbi⟩ ↦ hunc (hK.countable_of_isBiorthogonal hbi)⟩

end ContinuousMap

namespace NormedSpace

/-- Under `CH`, there exists a nonseparable real Banach space `X : Type u` of density `ℵ₁` with
strong dual of density `ℵ₁` in which every continuous biorthogonal system is countable while an
`ω₁`-indexed semibiorthogonal system exists. -/
theorem exists_nonseparable_banach_forall_isBiorthogonal_countable_of_ch
    (hch : Cardinal.ContinuumHypothesis) :
    ∃ (X : Type u) (hGrp : NormedAddCommGroup X)
      (hSp : @NormedSpace ℝ X _ hGrp.toSeminormedAddCommGroup),
      CompleteSpace X ∧
      TopologicalSpace.topologicalDensity X = Cardinal.aleph 1 ∧
      TopologicalSpace.topologicalDensity (StrongDual ℝ X) = Cardinal.aleph 1 ∧
      ¬ TopologicalSpace.SeparableSpace X ∧
      (∀ (ι : Type v) (x : ι → X) (f : ι → StrongDual ℝ X),
        @IsBiorthogonal ℝ X ι _ _ hSp x f → Countable ι) ∧
      ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → X)
        (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ X),
        IsSemibiorthogonal x f := by
  obtain ⟨K, hT, hK⟩ := ContinuousMap.kunen_exists_isKunenCompactum_of_ch.{u} hch
  have : CompactSpace K := hK.compactSpace
  obtain ⟨x, t, hsemi⟩ := hK.exists_omega_one_isSemibiorthogonal
  exact ⟨C(K, ℝ), inferInstance, inferInstance, inferInstance, hK.topologicalDensity_continuousMap,
    hK.topologicalDensity_strongDual, hK.not_separableSpace_continuousMap,
    fun _ _ _ hbi ↦ hK.countable_of_isBiorthogonal hbi,
    ⟨x, fun α ↦ ContinuousMap.evalCLM ℝ (t α), hsemi⟩⟩

end NormedSpace

/-! #### 3B. Corollaries of Todorcevic's `MA(ℵ₁)` Boolean Irredundance Theorem -/

namespace BooleanAlgebra

/-- Under full Martin's Axiom together with `¬ CH`, every uncountable Boolean algebra `B : Type u`
admits an `ω₁`-indexed irredundant family. -/
theorem exists_omega_one_isIrredundant_of_martinsAxiomFull_not_ch
    (hma : Cardinal.MartinsAxiomFull.{u}) (hnc : ¬ Cardinal.ContinuumHypothesis)
    (B : Type u) [BooleanAlgebra B] [Uncountable B] :
    ∃ a : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → B, IsIrredundant a :=
  todorcevic_exists_omega_one_isIrredundant_of_ma_aleph_one
    (hma.martinsAxiom_aleph_one_of_not_continuumHypothesis hnc) B

/-- Under Martin's Maximum (`MM`), every uncountable Boolean algebra `B : Type u` admits an
`ω₁`-indexed irredundant family. -/
theorem exists_omega_one_isIrredundant_of_martinsMaximum
    (hmm : Forcing.MartinsMaximum.{u}) (B : Type u) [BooleanAlgebra B] [Uncountable B] :
    ∃ a : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → B, IsIrredundant a :=
  todorcevic_exists_omega_one_isIrredundant_of_ma_aleph_one hmm.martinsAxiom_aleph_one B

/-- Cardinal form of Todorcevic's `MA(ℵ₁)` Boolean irredundance theorem: under `MA(ℵ₁)`, every
Boolean algebra `B : Type u` with `ℵ₁ ≤ #B` admits an `ω₁`-indexed irredundant family. -/
theorem exists_omega_one_isIrredundant_of_aleph_one_le_mk_of_martinsAxiom
    (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (B : Type u) [BooleanAlgebra B] (hB : Cardinal.aleph 1 ≤ #B) :
    ∃ a : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → B, IsIrredundant a := by
  have : Uncountable B := not_countable_iff.mp fun hcnt ↦
    not_le_of_gt Cardinal.aleph0_lt_aleph_one (hB.trans (Cardinal.mk_le_aleph0_iff.mpr hcnt))
  exact todorcevic_exists_omega_one_isIrredundant_of_ma_aleph_one hma B

end BooleanAlgebra

namespace StoneSpectrum

/-- Under `MA(ℵ₁)`, for every uncountable Boolean algebra `B : Type u`, `C(StoneSpectrum B, ℝ)`
admits an `ω₁`-indexed nice `2`-supported `(1, 2)`-bounded biorthogonal system formed by clopen
indicators `clopenIndicator (a α)` and Dirac differences `evalCLM ℝ (x α) - evalCLM ℝ (y α)`. -/
theorem exists_omega_one_nice_biorthogonal_of_martinsAxiom
    (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (B : Type u) [BooleanAlgebra B] [Uncountable B] :
    ∃ (a : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → B)
      (x y : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StoneSpectrum B),
      (∀ α, clopenIndicator (a α) (x α) = 1 ∧ clopenIndicator (a α) (y α) = 0) ∧
      (∀ α β, α ≠ β → clopenIndicator (a β) (x α) = clopenIndicator (a β) (y α)) ∧
      NormedSpace.IsBoundedBiorthogonal 1 2
        (fun α ↦ clopenIndicator (a α))
        (fun α ↦ ContinuousMap.evalCLM ℝ (x α) - ContinuousMap.evalCLM ℝ (y α)) := by
  obtain ⟨a, ha⟩ :=
    BooleanAlgebra.todorcevic_exists_omega_one_isIrredundant_of_ma_aleph_one hma B
  obtain ⟨x, y, hdiag, hoff, hbdd, -⟩ := ha.exists_nice_biorthogonal_stoneSpectrum
  exact ⟨a, x, y, hdiag, hoff, hbdd⟩

/-- Under `MA(ℵ₁)`, for every Boolean algebra `B : Type u` whose function space
`C(StoneSpectrum B, ℝ)` is nonseparable, `C(StoneSpectrum B, ℝ)` admits an `ω₁`-indexed
`(1, 2)`-bounded continuous biorthogonal system. -/
theorem exists_omega_one_isBoundedBiorthogonal_of_not_separable_of_martinsAxiom
    (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (B : Type u) [BooleanAlgebra B]
    (hns : ¬ TopologicalSpace.SeparableSpace C(StoneSpectrum B, ℝ)) :
    ∃ (g : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(StoneSpectrum B, ℝ))
      (φ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ C(StoneSpectrum B, ℝ)),
      NormedSpace.IsBoundedBiorthogonal 1 2 g φ := by
  have : Uncountable B := not_countable_iff.mp fun hcnt ↦ by
    have : SecondCountableTopology (StoneSpectrum B) :=
      (secondCountableTopology_iff_countable B).mpr hcnt
    exact hns separableSpace_continuousMap_of_secondCountable
  obtain ⟨a, x, y, -, -, hbdd⟩ := exists_omega_one_nice_biorthogonal_of_martinsAxiom hma B
  exact ⟨fun α ↦ clopenIndicator (a α),
    fun α ↦ ContinuousMap.evalCLM ℝ (x α) - ContinuousMap.evalCLM ℝ (y α), hbdd⟩

end StoneSpectrum

namespace ContinuousMap

/-- Spatial Stone duality corollary of Todorcevic's `MA(ℵ₁)` theorem: under `MA(ℵ₁)`, for every
non-second-countable compact Hausdorff totally disconnected space `K : Type u`, `C(K, ℝ)` admits
an `ω₁`-indexed `(1, 2)`-bounded continuous biorthogonal system. -/
theorem exists_omega_one_boundedBiorthogonal_of_totallyDisconnected_of_ma
    (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] [TotallyDisconnectedSpace K]
    (hns : ¬ SecondCountableTopology K) :
    ∃ (g : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ))
      (φ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ C(K, ℝ)),
      NormedSpace.IsBoundedBiorthogonal 1 2 g φ := by
  have : Uncountable (TopologicalSpace.Clopens K) :=
    StoneSpectrum.uncountable_clopens_of_not_secondCountable K hns
  obtain ⟨a, ha⟩ := BooleanAlgebra.todorcevic_exists_omega_one_isIrredundant_of_ma_aleph_one hma
    (TopologicalSpace.Clopens K)
  obtain ⟨g, p, q, -, -, -, hbdd⟩ := ha.exists_isBoundedBiorthogonal_continuousMap_of_clopens
  exact ⟨g, fun α ↦ ContinuousMap.evalCLM ℝ (p α) - ContinuousMap.evalCLM ℝ (q α), hbdd⟩

/-- Four-way equivalence under `MA(ℵ₁)` for every compact Hausdorff totally disconnected space
`K : Type u`: nonseparability of `C(K, ℝ)`, failure of second-countability of `K`, existence of an
uncountable continuous biorthogonal system in `C(K, ℝ)` indexed by a type in `Type u`, and
existence of an `ω₁`-indexed `(1, 2)`-bounded continuous biorthogonal system in `C(K, ℝ)` are
pairwise equivalent. -/
theorem tfae_not_separable_of_totallyDisconnected_of_ma
    (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] [TotallyDisconnectedSpace K] :
    List.TFAE
      [ ¬ TopologicalSpace.SeparableSpace C(K, ℝ),
        ¬ SecondCountableTopology K,
        ∃ (ι : Type u) (x : ι → C(K, ℝ)) (f : ι → StrongDual ℝ C(K, ℝ)),
          ¬ Countable ι ∧ NormedSpace.IsBiorthogonal x f,
        ∃ (g : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ))
          (φ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ C(K, ℝ)),
          NormedSpace.IsBoundedBiorthogonal 1 2 g φ ] := by
  tfae_have 1 → 2 := fun hns _ ↦ hns separableSpace_continuousMap_of_secondCountable
  tfae_have 2 → 4 := exists_omega_one_boundedBiorthogonal_of_totallyDisconnected_of_ma hma K
  tfae_have 4 → 3 := fun ⟨g, φ, hbdd⟩ ↦ by
    obtain ⟨Ω, _, e, hΩ_unc, he_strict⟩ := exists_type_u_uncountable_strictMono_Iio_omega_one.{u}
    exact ⟨Ω, g ∘ e, φ ∘ e, hΩ_unc, hbdd.isBiorthogonal.comp_injective he_strict.injective⟩
  tfae_have 3 → 1 := fun ⟨_, _, _, hunc, hbi⟩ _ ↦ hunc hbi.countable_of_separableSpace
  tfae_finish

/-- Under `MA(ℵ₁)`, for every compact Hausdorff totally disconnected space `K : Type u`, the
function space `C(K, ℝ)` is separable if and only if every continuous biorthogonal system in
`C(K, ℝ)` indexed by a type in `Type u` is countable. -/
theorem separable_iff_forall_isBiorthogonal_countable_of_totallyDisconnected_of_ma
    (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] [TotallyDisconnectedSpace K] :
    TopologicalSpace.SeparableSpace C(K, ℝ) ↔
      ∀ (ι : Type u) (x : ι → C(K, ℝ)) (f : ι → StrongDual ℝ C(K, ℝ)),
        NormedSpace.IsBiorthogonal x f → Countable ι := by
  have h13 := (tfae_not_separable_of_totallyDisconnected_of_ma hma K).out 1 3
  rw [← not_iff_not]
  simpa only [not_forall, Classical.not_imp, exists_prop, and_comm] using h13

end ContinuousMap

/-! #### 3C. Corollaries of Todorcevic's `MM` Banach Biorthogonal Theorem -/

namespace NormedSpace

/-- Cardinal density form of Todorcevic's `MM` theorem: under `MM`, every real Banach space
`X : Type u` with `ℵ₁ ≤ topologicalDensity X` admits an `ω₁`-indexed continuous biorthogonal
system. -/
@[megatheorem_corollary]
theorem exists_omega_one_isBiorthogonal_of_aleph_one_le_density_of_martinsMaximum
    (hmm : Forcing.MartinsMaximum.{u})
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hd : Cardinal.aleph 1 ≤ TopologicalSpace.topologicalDensity X) :
    ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → X)
      (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ X),
      IsBiorthogonal x f :=
  todorcevic_exists_omega_one_isBiorthogonal_of_mm hmm X
    (TopologicalSpace.aleph_one_le_topologicalDensity_iff_not_separableSpace.mp hd)

/-- Under `MM`, every nonseparable real Banach space `X : Type u` admits a unit-vector uniformly
bounded `ω₁`-indexed continuous biorthogonal system. -/
@[megatheorem_corollary]
theorem exists_omega_one_unit_isBoundedBiorthogonal_of_martinsMaximum
    (hmm : Forcing.MartinsMaximum.{u})
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hns : ¬ TopologicalSpace.SeparableSpace X) :
    ∃ M > (0 : ℝ),
      ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → X)
        (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ X),
        IsBoundedBiorthogonal 1 M x f ∧ ∀ α, ‖x α‖ = 1 := by
  obtain ⟨x₀, f₀, hbi₀⟩ := todorcevic_exists_omega_one_isBiorthogonal_of_mm hmm X hns
  obtain ⟨K, J, hK, hJ_unc, hbddJ, hunitJ, -⟩ :=
    hbi₀.exists_uncountable_unit_isBoundedBiorthogonal not_countable_Iio_omega_one
  have hle : #(Set.Iio (Ordinal.omega 1 : Ordinal.{u})) ≤ #J := by
    rw [card_Iio_omega_one, Cardinal.aleph_one_le_iff]
    exact lt_of_not_ge fun hcnt ↦ hJ_unc (Cardinal.le_aleph0_iff_set_countable.mp hcnt)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hle
  have hbddJ' := isBoundedBiorthogonal_iff.mp hbddJ
  exact ⟨(K : ℝ), Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hK),
    fun α ↦ (‖x₀ (e α).1‖⁻¹ : ℝ) • x₀ (e α).1, fun α ↦ (‖x₀ (e α).1‖ : ℝ) • f₀ (e α).1,
    isBoundedBiorthogonal_iff.mpr ⟨hbddJ.isBiorthogonal.comp_injective e.injective,
      fun α ↦ hbddJ'.2.1 (e α), fun α ↦ hbddJ'.2.2 (e α)⟩, fun α ↦ hunitJ (e α)⟩

/-- Under `MM`, every nonseparable real Banach space `X : Type u` contains an `ω₁`-indexed minimal
family. -/
@[megatheorem_corollary]
theorem exists_omega_one_isMinimalFamily_of_martinsMaximum
    (hmm : Forcing.MartinsMaximum.{u})
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hns : ¬ TopologicalSpace.SeparableSpace X) :
    ∃ x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → X, IsMinimalFamily ℝ x := by
  obtain ⟨x, _, hbi⟩ := todorcevic_exists_omega_one_isBiorthogonal_of_mm hmm X hns
  exact ⟨x, hbi.isMinimalFamily⟩

/-- Under `MM`, a real Banach space `X : Type u` is separable if and only if every continuous
biorthogonal system in `X` indexed by a type in `Type u` is countable. -/
@[megatheorem_corollary]
theorem separableSpace_iff_forall_isBiorthogonal_countable_of_martinsMaximum
    (hmm : Forcing.MartinsMaximum.{u})
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    TopologicalSpace.SeparableSpace X ↔
      ∀ (ι : Type u) (x : ι → X) (f : ι → StrongDual ℝ X),
        IsBiorthogonal x f → Countable ι := by
  refine ⟨fun _ _ _ _ hbi ↦ hbi.countable_of_separableSpace, fun hcnt ↦ ?_⟩
  by_contra hns
  obtain ⟨x, f, hbi⟩ := todorcevic_exists_omega_one_isBiorthogonal_of_mm hmm X hns
  obtain ⟨Ω, _, e, hΩ_unc, he_strict⟩ := exists_type_u_uncountable_strictMono_Iio_omega_one.{u}
  exact hΩ_unc (hcnt Ω (x ∘ e) (f ∘ e) (hbi.comp_injective he_strict.injective))

/-- **Unified `CH` vs. `MM` Banach Biorthogonal Dichotomy**: under `CH`, there exists a
nonseparable real Banach space in `Type u` all of whose continuous biorthogonal systems are
countable; under `MM`, every nonseparable real Banach space in `Type u` admits an `ω₁`-indexed
continuous biorthogonal system. -/
@[megatheorem_corollary]
theorem banach_biorthogonal_ch_vs_mm_separation :
    (Cardinal.ContinuumHypothesis →
      ∃ (X : Type u) (hGrp : NormedAddCommGroup X)
        (hSp : @NormedSpace ℝ X _ hGrp.toSeminormedAddCommGroup),
        CompleteSpace X ∧ ¬ TopologicalSpace.SeparableSpace X ∧
        ∀ (ι : Type v) (x : ι → X) (f : ι → StrongDual ℝ X),
          @IsBiorthogonal ℝ X ι _ _ hSp x f → Countable ι) ∧
    (Forcing.MartinsMaximum.{u} →
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
        ¬ TopologicalSpace.SeparableSpace X →
        ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → X)
          (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ X),
          IsBiorthogonal x f) := by
  refine ⟨fun hch ↦ ?_, fun hmm X _ _ _ hns ↦
    todorcevic_exists_omega_one_isBiorthogonal_of_mm hmm X hns⟩
  obtain ⟨X, hGrp, hSp, hC, -, -, hns, hcnt, -⟩ :=
    exists_nonseparable_banach_forall_isBiorthogonal_countable_of_ch.{u, v} hch
  exact ⟨X, hGrp, hSp, hC, hns, hcnt⟩

end NormedSpace

namespace ContinuousMap

/-- Under Martin's Maximum (`MM`), no Kunen compactum exists in `Type u`. -/
@[megatheorem_corollary]
theorem not_exists_isKunenCompactum_of_martinsMaximum
    (hmm : Forcing.MartinsMaximum.{u}) :
    ¬ ∃ (K : Type u) (hT : TopologicalSpace K), @IsKunenCompactum K hT := by
  rintro ⟨K, hT, hK⟩
  have : CompactSpace K := hK.compactSpace
  obtain ⟨x, f, hbi⟩ := NormedSpace.todorcevic_exists_omega_one_isBiorthogonal_of_mm hmm C(K, ℝ)
    hK.not_separableSpace_continuousMap
  exact not_countable_Iio_omega_one (hK.countable_of_isBiorthogonal hbi)

/-! #### 3D. Corollaries of Todorcevic's ZFC `d(C(K, ℝ)) > ℵ₁` Semibiorthogonal Theorem -/

/-- Weight form of Todorcevic's ZFC semibiorthogonal theorem: for every compact Hausdorff space
`K : Type u` with `ℵ₁ < topologicalWeight K`, `C(K, ℝ)` admits an `ω₁`-indexed semibiorthogonal
system in ZFC. -/
theorem exists_omega_one_isSemibiorthogonal_of_aleph_one_lt_weight
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (hw : Cardinal.aleph 1 < TopologicalSpace.topologicalWeight K) :
    ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ))
      (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ C(K, ℝ)),
      NormedSpace.IsSemibiorthogonal x f := by
  have : Infinite K :=
    infinite_of_aleph0_lt_topologicalWeight (Cardinal.aleph0_lt_aleph_one.trans hw)
  refine todorcevic_exists_omega_one_isSemibiorthogonal_of_aleph_one_lt_density K ?_
  rwa [topologicalDensity_eq_topologicalWeight K]

/-- Contrapositive ZFC density bound: if `K : Type u` is a compact Hausdorff space such that
`C(K, ℝ)` admits no `ω₁`-indexed semibiorthogonal system, then
`topologicalDensity C(K, ℝ) ≤ ℵ₁`. -/
theorem topologicalDensity_le_aleph_one_of_not_exists_semibiorthogonal
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (hno : ¬ ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ))
      (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ C(K, ℝ)),
      NormedSpace.IsSemibiorthogonal x f) :
    TopologicalSpace.topologicalDensity C(K, ℝ) ≤ Cardinal.aleph 1 := by
  by_contra hlt; push Not at hlt
  exact hno (todorcevic_exists_omega_one_isSemibiorthogonal_of_aleph_one_lt_density K hlt)

/-- Contrapositive ZFC weight bound: if `K : Type u` is a compact Hausdorff space such that
`C(K, ℝ)` admits no `ω₁`-indexed semibiorthogonal system, then `topologicalWeight K ≤ ℵ₁`. -/
theorem topologicalWeight_le_aleph_one_of_not_exists_semibiorthogonal
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (hno : ¬ ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ))
      (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ C(K, ℝ)),
      NormedSpace.IsSemibiorthogonal x f) :
    TopologicalSpace.topologicalWeight K ≤ Cardinal.aleph 1 := by
  by_contra hlt; push Not at hlt
  exact hno (exists_omega_one_isSemibiorthogonal_of_aleph_one_lt_weight K hlt)

end ContinuousMap

/-- Boolean-algebra Stone specialization of Todorcevic's ZFC theorem: for every Boolean algebra
`B : Type u` with `ℵ₁ < #B`, `C(StoneSpectrum B, ℝ)` admits an `ω₁`-indexed semibiorthogonal
system in ZFC. -/
theorem StoneSpectrum.exists_omega_one_isSemibiorthogonal_of_aleph_one_lt_mk
    (B : Type u) [BooleanAlgebra B] (hB : Cardinal.aleph 1 < #B) :
    ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(StoneSpectrum B, ℝ))
      (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ C(StoneSpectrum B, ℝ)),
      NormedSpace.IsSemibiorthogonal x f := by
  have : Infinite B := Cardinal.infinite_iff.mpr ((Cardinal.aleph0_le_aleph 1).trans hB.le)
  refine ContinuousMap.exists_omega_one_isSemibiorthogonal_of_aleph_one_lt_weight
    (StoneSpectrum B) ?_
  rwa [StoneSpectrum.topologicalWeight_eq_mk]

end MegatheoremCorollaries

end
