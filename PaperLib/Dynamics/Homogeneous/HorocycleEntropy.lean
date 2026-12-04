module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.Homogeneous.Mautner
public import PaperLib.Dynamics.Homogeneous.QuotientMeasure
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnimodularLattice
public import PaperLib.Dynamics.TopologicalEntropy.OpenCover
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Horocycle Flows on $\mathrm{SL}(2, \mathbb{R}) / \Gamma$: Ergodicity and Zero Entropy

Under standard Lean axioms, homogeneous dynamics for the upper and lower horocycle flows on
left-coset quotients
$\mathrm{SL}(2, \mathbb{R}) / \Gamma$:
1. Lower horocycle subgroup `Dynamics.sl2LowerHorocycleSubgroup` and Weyl element
   `Dynamics.sl2WeylElement` $\in \mathrm{SL}(2, \mathbb{Z})$ intertwining $u^+(s)$, $u^-(s)$,
   and $g_t$.
2. Unconditional Mautner ergodicity of `sl2LowerHorocycleSubgroup` and `sl2UpperHorocycleSubgroup`
   for any $\mathrm{SL}(2, \mathbb{R})$-ergodic Borel probability measure and for
   `QuotientGroup.quotientProbMeasure` on any measure lattice $\Gamma$.
3. Quadratic conjugation shear bound under `Matrix.Norms.Elementwise`, zero Kolmogorov–Sinai
   entropy (`kolmogorovSinaiEntropy_sl2LowerHorocycle_eq_zero`,
   `kolmogorovSinaiEntropy_sl2UpperHorocycle_eq_zero`), and zero topological entropy
   (`akmEntropy_sl2LowerHorocycle_eq_zero`, `akmEntropy_sl2UpperHorocycle_eq_zero`).
4. Concrete Dirac and non-Dirac two-point witnesses on
   $\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$.
-/

public section

open Filter Finset Function MeasureTheory Set Topology
open scoped ENNReal MatrixGroups NNReal

namespace Dynamics

/-! ### 1. Lower horocycle subgroup, Weyl element, and conjugation identities -/

section LowerHorocycleAndWeyl

/-- Addition of real parameters maps to matrix multiplication under `Dynamics.sl2LowerHorocycle`. -/
theorem sl2LowerHorocycle_add (s₁ s₂ : ℝ) :
    sl2LowerHorocycle (s₁ + s₂) = sl2LowerHorocycle s₁ * sl2LowerHorocycle s₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, add_comm]

/-- Inversion negates the parameter of `Dynamics.sl2LowerHorocycle`. -/
@[simp, grind =] lemma sl2LowerHorocycle_inv (s : ℝ) :
    (sl2LowerHorocycle s)⁻¹ = sl2LowerHorocycle (-s) :=
  inv_eq_of_mul_eq_one_right
    (by rw [← sl2LowerHorocycle_add, add_neg_cancel, sl2LowerHorocycle_zero])

/-- Natural-number powers scale the parameter of `Dynamics.sl2LowerHorocycle`. -/
@[simp, grind =] lemma sl2LowerHorocycle_pow (s : ℝ) (n : ℕ) :
    sl2LowerHorocycle s ^ n = sl2LowerHorocycle (n * s) := by
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, ← sl2LowerHorocycle_add]; congr 1; push_cast; ring

/-- Natural-number powers scale the parameter of `Dynamics.sl2UpperHorocycle`. -/
@[simp, grind =] lemma sl2UpperHorocycle_pow (s : ℝ) (n : ℕ) :
    sl2UpperHorocycle s ^ n = sl2UpperHorocycle (n * s) := by
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, ← sl2UpperHorocycle_add]; congr 1; push_cast; ring

/-- The lower horocycle one-parameter map `Dynamics.sl2LowerHorocycle` is continuous. -/
@[fun_prop] lemma continuous_sl2LowerHorocycle : Continuous sl2LowerHorocycle := by
  refine continuous_induced_rng.mpr (continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ ?_)
  have h : Continuous fun s : ℝ ↦ if i = j then (1 : ℝ) else if i = 1 ∧ j = 0 then s else 0 := by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, and_self,
        ↓reduceIte] <;> fun_prop
  exact h.congr fun s ↦ (sl2LowerHorocycle_apply s i j).symm

/-- Bundled homomorphism `Multiplicative ℝ →* SL(2, ℝ)` for the lower horocycle flow. -/
def sl2LowerHorocycleHom : Multiplicative ℝ →* SL(2, ℝ) where
  toFun s := sl2LowerHorocycle (Multiplicative.toAdd s)
  map_one' := sl2LowerHorocycle_zero
  map_mul' r s := sl2LowerHorocycle_add (Multiplicative.toAdd r) (Multiplicative.toAdd s)

/-- Definitional unfolding of `Dynamics.sl2LowerHorocycleHom`. -/
lemma sl2LowerHorocycleHom_def (s : Multiplicative ℝ) :
    sl2LowerHorocycleHom s = sl2LowerHorocycle (Multiplicative.toAdd s) := by
  rw [sl2LowerHorocycleHom]; rfl

/-- Evaluation of `Dynamics.sl2LowerHorocycleHom` on `Multiplicative.ofAdd s`. -/
@[simp, grind =] lemma sl2LowerHorocycleHom_ofAdd (s : ℝ) :
    sl2LowerHorocycleHom (Multiplicative.ofAdd s) = sl2LowerHorocycle s := by
  rw [sl2LowerHorocycleHom_def, toAdd_ofAdd]

/-- The lower-unitriangular horocycle subgroup $\{u^-(s) \mid s \in \mathbb{R}\} \le
\mathrm{SL}(2, \mathbb{R})$. -/
def sl2LowerHorocycleSubgroup : Subgroup SL(2, ℝ) := sl2LowerHorocycleHom.range

/-- Definitional unfolding of `Dynamics.sl2LowerHorocycleSubgroup`. -/
theorem sl2LowerHorocycleSubgroup_def :
    sl2LowerHorocycleSubgroup = sl2LowerHorocycleHom.range := by rfl

/-- Membership characterization of `Dynamics.sl2LowerHorocycleSubgroup`. -/
@[simp, grind =] theorem mem_sl2LowerHorocycleSubgroup_iff {g : SL(2, ℝ)} :
    g ∈ sl2LowerHorocycleSubgroup ↔ ∃ s : ℝ, sl2LowerHorocycle s = g :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨Multiplicative.toAdd s, by simpa [sl2LowerHorocycleHom_def] using hs⟩,
   fun ⟨s, hs⟩ ↦ ⟨Multiplicative.ofAdd s, by simpa using hs⟩⟩

/-- Every lower horocycle matrix `sl2LowerHorocycle s` belongs to `sl2LowerHorocycleSubgroup`. -/
lemma sl2LowerHorocycle_mem_sl2LowerHorocycleSubgroup (s : ℝ) :
    sl2LowerHorocycle s ∈ sl2LowerHorocycleSubgroup :=
  mem_sl2LowerHorocycleSubgroup_iff.mpr ⟨s, rfl⟩

/-- The standard Weyl element $w = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \in
\mathrm{SL}(2, \mathbb{R})$. -/
def sl2WeylElement : SL(2, ℝ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0,
    by rw [Matrix.det_fin_two]; simp⟩

/-- Definitional matrix formula for `Dynamics.sl2WeylElement`. -/
lemma sl2WeylElement_def :
    (sl2WeylElement : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := by rw [sl2WeylElement]

/-- Entry evaluation of `Dynamics.sl2WeylElement`. -/
@[simp, grind =] lemma sl2WeylElement_apply (i j : Fin 2) :
    sl2WeylElement i j = if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := by
  rw [sl2WeylElement_def, Matrix.of_apply]

/-- The Weyl element squares to $-I$ in $\mathrm{SL}(2, \mathbb{R})$. -/
@[simp] theorem sl2WeylElement_sq : sl2WeylElement * sl2WeylElement = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The Weyl element lies in the modular subgroup $\mathrm{SL}(2, \mathbb{Z})$. -/
theorem sl2WeylElement_mem_specialLinearIntSubgroup :
    sl2WeylElement ∈ specialLinearIntSubgroup 2 := by
  refine (mem_specialLinearIntSubgroup_iff _).mpr ?_
  let wZ : SL(2, ℤ) := ⟨Matrix.of ![![0, -1], ![1, 0]], by rw [Matrix.det_fin_two]; norm_num⟩
  refine ⟨wZ, Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
  rw [Matrix.SpecialLinearGroup.map_apply_coe]; fin_cases i <;> fin_cases j <;> simp [wZ]

private lemma sl2WeylElement_inv_eq_neg : sl2WeylElement⁻¹ = -sl2WeylElement :=
  inv_eq_of_mul_eq_one_right (by rw [mul_neg, sl2WeylElement_sq, neg_neg])

/-- Weyl conjugation maps upper horocycles to reversed lower horocycles. -/
theorem sl2WeylElement_conj_sl2UpperHorocycle (s : ℝ) :
    sl2WeylElement * sl2UpperHorocycle s * sl2WeylElement⁻¹ = sl2LowerHorocycle (-s) := by
  rw [sl2WeylElement_inv_eq_neg]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Weyl conjugation maps lower horocycles to reversed upper horocycles. -/
theorem sl2WeylElement_conj_sl2LowerHorocycle (s : ℝ) :
    sl2WeylElement * sl2LowerHorocycle s * sl2WeylElement⁻¹ = sl2UpperHorocycle (-s) := by
  rw [sl2WeylElement_inv_eq_neg]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Weyl conjugation reverses the planar geodesic flow: $w g_t w^{-1} = g_{-t}$. -/
theorem sl2WeylElement_conj_sl2Geodesic (t : ℝ) :
    sl2WeylElement * sl2Geodesic t * sl2WeylElement⁻¹ = sl2Geodesic (-t) := by
  rw [sl2WeylElement_inv_eq_neg]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

end LowerHorocycleAndWeyl

/-! ### 2. Quotient regularity and Mautner ergodicity of horocycle flows -/

section QuotientRegularityAndErgodicity

private lemma sl2Quotient_instances {Γ : Subgroup SL(2, ℝ)} (hΓ : IsClosed (Γ : Set SL(2, ℝ))) :
    LocallyCompactSpace SL(2, ℝ) ∧ PolishSpace SL(2, ℝ) ∧
    T2Space (SL(2, ℝ) ⧸ Γ) ∧ LocallyCompactSpace (SL(2, ℝ) ⧸ Γ) ∧
    SecondCountableTopology (SL(2, ℝ) ⧸ Γ) ∧
    @BorelSpace (SL(2, ℝ) ⧸ Γ) _ Quotient.instMeasurableSpace := by
  have _ : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) := Pi.locallyCompactSpace_of_finite
  have _ : PolishSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (PolishSpace (Fin 2 → Fin 2 → ℝ))
  have _ : LocallyCompactSpace SL(2, ℝ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  have _ : PolishSpace SL(2, ℝ) := Matrix.SpecialLinearGroup.isClosedEmbedding_val.polishSpace
  have _ : IsClosed (Γ : Set SL(2, ℝ)) := hΓ
  have _ : T2Space (SL(2, ℝ) ⧸ Γ) := QuotientGroup.instT2Space
  have _ : LocallyCompactSpace (SL(2, ℝ) ⧸ Γ) :=
    QuotientGroup.isOpenQuotientMap_mk.locallyCompactSpace
  have _ : SecondCountableTopology (SL(2, ℝ) ⧸ Γ) :=
    QuotientGroup.isOpenQuotientMap_mk.secondCountableTopology
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    CosetSpace.borelSpace⟩

private lemma innerRegularCompactLTTop_of_lc {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    μ.InnerRegularCompactLTTop := by
  have _ : TopologicalSpace.MetrizableSpace X :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  let K : CompactExhaustion X := CompactExhaustion.choice X
  have htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : Set X, IsCompact C ∧ μ Cᶜ < ε := fun ε hε ↦ by
    have hlim : Tendsto (fun n : ℕ ↦ μ (K n)ᶜ) atTop (𝓝 0) := by
      have hinter : (⋂ n : ℕ, (K n)ᶜ) = ∅ := by rw [← compl_iUnion, K.iUnion_eq, Set.compl_univ]
      simpa only [Function.comp_def, hinter, measure_empty] using
        tendsto_measure_iInter_atTop
          (fun n ↦ (K.isCompact n).isClosed.measurableSet.compl.nullMeasurableSet)
          (fun _ _ h ↦ compl_subset_compl.mpr (K.subset h)) ⟨0, measure_ne_top μ _⟩
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    exact ⟨K n, K.isCompact n, hn⟩
  have hcl : μ.InnerRegularWRT IsCompact IsClosed :=
    MeasureTheory.innerRegularWRT_of_exists_compl_lt (fun _ _ hA hB ↦ hA.inter_right hB) htight
  exact ⟨Measure.InnerRegularWRT.measurableSet_of_isOpen
    (hcl.trans (Measure.InnerRegularWRT.of_pseudoMetrizableSpace μ))
    fun _ _ hK hU ↦ hK.inter_right hU.isClosed_compl⟩

private lemma ergodicSMul_sl2_subgroup_of_mautner {Γ H : Subgroup SL(2, ℝ)}
    (hΓ : IsClosed (Γ : Set SL(2, ℝ))) [MeasurableSpace (SL(2, ℝ) ⧸ Γ)]
    [BorelSpace (SL(2, ℝ) ⧸ Γ)] {ν : Measure (SL(2, ℝ) ⧸ Γ)} [IsProbabilityMeasure ν]
    [ErgodicSMul SL(2, ℝ) (SL(2, ℝ) ⧸ Γ) ν]
    (hmautner : ∀ {π : ContRepresentation ℂ SL(2, ℝ) (meanZeroLp ℂ ν)},
      π.IsUnitary → π.IsJointlyContinuous →
      ∀ u : meanZeroLp ℂ ν, (∀ h : H, π (h : SL(2, ℝ)) u = u) → ∀ g : SL(2, ℝ), π g u = u) :
    ErgodicSMul H (SL(2, ℝ) ⧸ Γ) ν := by
  obtain ⟨_, _, _, _, _, _⟩ := sl2Quotient_instances hΓ
  have _ : ν.InnerRegularCompactLTTop := innerRegularCompactLTTop_of_lc ν
  have hunit : (koopmanMeanZeroRep ℂ ν SL(2, ℝ)).IsUnitary :=
    isUnitary_koopmanMeanZeroRep ℂ ν SL(2, ℝ)
  have hsc : (koopmanMeanZeroRep ℂ ν SL(2, ℝ)).IsJointlyContinuous :=
    hunit.isJointlyContinuous_iff_forall_continuous_apply.mpr fun u ↦
      Topology.IsInducing.subtypeVal.continuous_iff.mpr <|
        ((isJointlyContinuous_koopmanRep SL(2, ℝ) ν ℂ ℂ).continuous_apply u.1).congr fun g ↦
          (coe_koopmanMeanZeroRep_apply ℂ ν g u).symm
  rw [ergodicSMul_subgroup_iff_invariants_meanZeroLp_eq_bot ℂ ν, eq_bot_iff]
  intro u hu
  have hu_all := hmautner hunit hsc u ((ContRepresentation.mem_invariants u).mp hu)
  have htop : ErgodicSMul (⊤ : Subgroup SL(2, ℝ)) (SL(2, ℝ) ⧸ Γ) ν :=
    ⟨fun {A} hA hinv ↦ aeconst_of_forall_preimage_smul_ae_eq SL(2, ℝ) hA.nullMeasurableSet
      fun g ↦ hinv ⟨g, trivial⟩⟩
  have hbot :
      ((koopmanMeanZeroRep ℂ ν SL(2, ℝ)).restrict (⊤ : Subgroup SL(2, ℝ)).subtype).invariants = ⊥ :=
    (ergodicSMul_subgroup_iff_invariants_meanZeroLp_eq_bot ℂ ν _).mp htop
  exact (Submodule.mem_bot ℂ).mpr ((Submodule.mem_bot ℂ).mp
    (hbot ▸ (ContRepresentation.mem_invariants u).mpr fun g ↦ hu_all g.1))

/-- **Mautner ergodicity of the lower horocycle flow** for any $\mathrm{SL}(2, \mathbb{R})$-ergodic
Borel probability measure $\nu$ on $\mathrm{SL}(2, \mathbb{R}) / \Gamma$ ($\Gamma$ closed). -/
theorem ergodicSMul_sl2LowerHorocycleSubgroup_of_ergodicSMul
    {Γ : Subgroup SL(2, ℝ)} (hΓ : IsClosed (Γ : Set SL(2, ℝ)))
    [MeasurableSpace (SL(2, ℝ) ⧸ Γ)] [BorelSpace (SL(2, ℝ) ⧸ Γ)]
    {ν : Measure (SL(2, ℝ) ⧸ Γ)} [IsProbabilityMeasure ν]
    [ErgodicSMul SL(2, ℝ) (SL(2, ℝ) ⧸ Γ) ν] :
    ErgodicSMul sl2LowerHorocycleSubgroup (SL(2, ℝ) ⧸ Γ) ν :=
  ergodicSMul_sl2_subgroup_of_mautner hΓ fun hu hsc _ hinv ↦
    sl2_apply_eq_self_of_forall_sl2LowerHorocycle_eq hu hsc fun s ↦
      hinv ⟨sl2LowerHorocycle s, sl2LowerHorocycle_mem_sl2LowerHorocycleSubgroup s⟩

/-- **Mautner ergodicity of the upper horocycle flow** for any $\mathrm{SL}(2, \mathbb{R})$-ergodic
Borel probability measure $\nu$ on $\mathrm{SL}(2, \mathbb{R}) / \Gamma$ ($\Gamma$ closed). -/
theorem ergodicSMul_sl2UpperHorocycleSubgroup_of_ergodicSMul
    {Γ : Subgroup SL(2, ℝ)} (hΓ : IsClosed (Γ : Set SL(2, ℝ)))
    [MeasurableSpace (SL(2, ℝ) ⧸ Γ)] [BorelSpace (SL(2, ℝ) ⧸ Γ)]
    {ν : Measure (SL(2, ℝ) ⧸ Γ)} [IsProbabilityMeasure ν]
    [ErgodicSMul SL(2, ℝ) (SL(2, ℝ) ⧸ Γ) ν] :
    ErgodicSMul sl2UpperHorocycleSubgroup (SL(2, ℝ) ⧸ Γ) ν :=
  ergodicSMul_sl2_subgroup_of_mautner hΓ fun hu hsc _ hinv ↦
    sl2_apply_eq_self_of_forall_sl2UpperHorocycle_eq hu hsc fun s ↦
      hinv ⟨sl2UpperHorocycle s, mem_sl2UpperHorocycleSubgroup_iff.mpr ⟨s, rfl⟩⟩

private lemma quotientProbMeasure_sl2_setup {Γ : Subgroup SL(2, ℝ)} {μ : Measure SL(2, ℝ)}
    [μ.IsHaarMeasure] [μ.Regular] (hΓ : Γ.IsMeasureLattice μ) {𝓕 : Set SL(2, ℝ)}
    (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) :
    BorelSpace (SL(2, ℝ) ⧸ Γ) ∧
      IsProbabilityMeasure (QuotientGroup.quotientProbMeasure Γ μ 𝓕) ∧
      ErgodicSMul SL(2, ℝ) (SL(2, ℝ) ⧸ Γ) (QuotientGroup.quotientProbMeasure Γ μ 𝓕) := by
  obtain ⟨_, _, _, _, _, hB⟩ := sl2Quotient_instances hΓ.isClosed
  have _ : Countable Γ := hΓ.countable
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_of_isMeasureLattice hΓ
  have _ : μ.IsInvInvariant := ⟨by
    let c : ℝ≥0∞ := Measure.haarScalarFactor μ.inv μ
    have hc : μ.inv = c • μ := Measure.isMulLeftInvariant_eq_smul_of_regular μ.inv μ
    have μeq : μ = c ^ 2 • μ := by
      have hmap2 : Measure.map Inv.inv (Measure.map Inv.inv μ) = c ^ 2 • μ := by
        rw [← Measure.inv_def μ, hc, Measure.map_smul _ (by fun_prop), ← Measure.inv_def μ, hc,
          smul_smul, pow_two]
      rw [Measure.map_map continuous_inv.measurable continuous_inv.measurable] at hmap2
      simpa only [inv_involutive, Function.Involutive.comp_self, Measure.map_id] using hmap2
    have K : TopologicalSpace.PositiveCompacts SL(2, ℝ) := Classical.arbitrary _
    have hc2 : c ^ 2 = 1 ^ 2 := (ENNReal.mul_left_inj
      ((isOpen_interior.measure_pos μ K.interior_nonempty).trans_le
        (measure_mono interior_subset)).ne' K.isCompact.measure_lt_top.ne).mp
      (by conv_rhs => rw [μeq]; simp)
    rw [hc, (ENNReal.pow_right_strictMono two_ne_zero).injective hc2, one_smul]⟩
  have hinv_dom : IsFundamentalDomain Γ (Inv.inv ⁻¹' 𝓕) μ :=
    h𝓕.preimage_of_equiv (Measure.measurePreserving_inv μ).quasiMeasurePreserving
      ((Subgroup.equivOp Γ).symm.bijective.comp inv_involutive.bijective) fun γ x ↦ by
      change ((MulOpposite.unop γ.1)⁻¹ * x)⁻¹ = x⁻¹ * MulOpposite.unop γ.1
      rw [mul_inv_rev, inv_inv]
  have hvol : μ 𝓕 = covolume Γ SL(2, ℝ) μ := by
    rw [← Measure.measure_preimage_inv (μ := μ) (A := 𝓕), hinv_dom.covolume_eq_volume μ]
  exact ⟨hB, QuotientGroup.isProbabilityMeasure_quotientProbMeasure
      (hvol ▸ hΓ.covolume_ne_zero) (hvol ▸ hΓ.covolume_ne_top),
    QuotientGroup.ergodicSMul_quotientProbMeasure h𝓕⟩

/-- **Mautner ergodicity of the lower horocycle flow on a lattice quotient** for any measure
lattice $\Gamma \le \mathrm{SL}(2, \mathbb{R})$ and fundamental domain $\mathcal{F}$. -/
theorem ergodicSMul_sl2LowerHorocycleSubgroup_quotientProbMeasure
    {Γ : Subgroup SL(2, ℝ)} {μ : Measure SL(2, ℝ)} [μ.IsHaarMeasure] [μ.Regular]
    (hΓ : Γ.IsMeasureLattice μ) {𝓕 : Set SL(2, ℝ)} (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) :
    ErgodicSMul sl2LowerHorocycleSubgroup (SL(2, ℝ) ⧸ Γ)
      (QuotientGroup.quotientProbMeasure Γ μ 𝓕) := by
  obtain ⟨_, _, _⟩ := quotientProbMeasure_sl2_setup hΓ h𝓕
  exact ergodicSMul_sl2LowerHorocycleSubgroup_of_ergodicSMul hΓ.isClosed

/-- **Mautner ergodicity of the upper horocycle flow on a lattice quotient** for any measure
lattice $\Gamma \le \mathrm{SL}(2, \mathbb{R})$ and fundamental domain $\mathcal{F}$. -/
theorem ergodicSMul_sl2UpperHorocycleSubgroup_quotientProbMeasure
    {Γ : Subgroup SL(2, ℝ)} {μ : Measure SL(2, ℝ)} [μ.IsHaarMeasure] [μ.Regular]
    (hΓ : Γ.IsMeasureLattice μ) {𝓕 : Set SL(2, ℝ)} (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) :
    ErgodicSMul sl2UpperHorocycleSubgroup (SL(2, ℝ) ⧸ Γ)
      (QuotientGroup.quotientProbMeasure Γ μ 𝓕) := by
  obtain ⟨_, _, _⟩ := quotientProbMeasure_sl2_setup hΓ h𝓕
  exact ergodicSMul_sl2UpperHorocycleSubgroup_of_ergodicSMul hΓ.isClosed

end QuotientRegularityAndErgodicity

/-! ### 3. Quadratic shear bound for horocycle conjugation -/

section PolynomialShearBound

open scoped Matrix.Norms.Elementwise

private lemma abs_four_term_le {a b c d t M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M)
    (hd : |d| ≤ M) : |a + t * b - t * c - t ^ 2 * d| ≤ (1 + |t|) ^ 2 * M := by
  calc |a + t * b - t * c - t ^ 2 * d|
      ≤ |a + t * b - t * c| + |t ^ 2 * d| := abs_sub _ _
    _ ≤ (|a + t * b| + |t * c|) + |t ^ 2 * d| := by gcongr; exact abs_sub _ _
    _ ≤ ((|a| + |t * b|) + |t * c|) + |t ^ 2 * d| := by gcongr; exact abs_add_le _ _
    _ = |a| + |t| * |b| + |t| * |c| + |t| ^ 2 * |d| := by simp only [abs_mul, abs_pow]
    _ ≤ M + |t| * M + |t| * M + |t| ^ 2 * M := by gcongr
    _ = (1 + |t|) ^ 2 * M := by ring

/-- **Quadratic shear bound for lower horocycle conjugation** under the entrywise matrix norm:
$\|u^-(t) g u^-(t)^{-1} - I\|_\infty \le (1 + |t|)^2 \|g - I\|_\infty$. -/
theorem norm_sl2LowerHorocycle_conj_sub_one_le (t : ℝ) (g : SL(2, ℝ)) :
    ‖((sl2LowerHorocycle t * g * (sl2LowerHorocycle t)⁻¹ : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ) - 1‖ ≤
      (1 + |t|) ^ 2 * ‖(g : Matrix (Fin 2) (Fin 2) ℝ) - 1‖ := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) - 1
  have hE (i j : Fin 2) : |E i j| ≤ ‖E‖ := by
    simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm E (i := i) (j := j)
  have h1 : ‖E‖ + |t| * ‖E‖ ≤ (1 + |t|) ^ 2 * ‖E‖ := by
    have : 0 ≤ (|t| + |t| ^ 2) * ‖E‖ := mul_nonneg (by positivity) (norm_nonneg E); linarith
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j; rw [Real.norm_eq_abs, sl2LowerHorocycle_inv]
  have h00 := hE 0 0; have h01 := hE 0 1; have h10 := hE 1 0; have h11 := hE 1 1
  have hg00 : g 0 0 - 1 = E 0 0 := by simp [E]
  have hg01 : g 0 1 = E 0 1 := by simp [E]
  have hg10 : g 1 0 = E 1 0 := by simp [E]
  have hg11 : g 1 1 - 1 = E 1 1 := by simp [E]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.sub_apply, Matrix.one_apply,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      sl2LowerHorocycle_apply, zero_ne_one, one_ne_zero, and_self, and_false, false_and,
      ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero]
  · rw [show g 0 0 + g 0 1 * -t - 1 = E 0 0 - t * E 0 1 by rw [← hg00, ← hg01]; ring]
    exact (abs_sub _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg t])
  · rw [hg01]; linarith [mul_nonneg (abs_nonneg t) (norm_nonneg E)]
  · rw [show t * g 0 0 + g 1 0 + (t * g 0 1 + g 1 1) * -t =
        E 1 0 + t * E 0 0 - t * E 1 1 - t ^ 2 * E 0 1 by
      rw [← hg00, ← hg01, ← hg10, ← hg11]; ring]
    exact abs_four_term_le h10 h00 h11 h01
  · rw [show t * g 0 1 + g 1 1 - 1 = E 1 1 + t * E 0 1 by rw [← hg01, ← hg11]; ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg t])

/-- **Quadratic shear bound for upper horocycle conjugation** under the entrywise matrix norm:
$\|u^+(t) g u^+(t)^{-1} - I\|_\infty \le (1 + |t|)^2 \|g - I\|_\infty$. -/
theorem norm_sl2UpperHorocycle_conj_sub_one_le (t : ℝ) (g : SL(2, ℝ)) :
    ‖((sl2UpperHorocycle t * g * (sl2UpperHorocycle t)⁻¹ : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ) - 1‖ ≤
      (1 + |t|) ^ 2 * ‖(g : Matrix (Fin 2) (Fin 2) ℝ) - 1‖ := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) - 1
  have hE (i j : Fin 2) : |E i j| ≤ ‖E‖ := by
    simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm E (i := i) (j := j)
  have h1 : ‖E‖ + |t| * ‖E‖ ≤ (1 + |t|) ^ 2 * ‖E‖ := by
    have : 0 ≤ (|t| + |t| ^ 2) * ‖E‖ := mul_nonneg (by positivity) (norm_nonneg E); linarith
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j; rw [Real.norm_eq_abs, sl2UpperHorocycle_inv]
  have h00 := hE 0 0; have h01 := hE 0 1; have h10 := hE 1 0; have h11 := hE 1 1
  have hg00 : g 0 0 - 1 = E 0 0 := by simp [E]
  have hg01 : g 0 1 = E 0 1 := by simp [E]
  have hg10 : g 1 0 = E 1 0 := by simp [E]
  have hg11 : g 1 1 - 1 = E 1 1 := by simp [E]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.sub_apply, Matrix.one_apply,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      sl2UpperHorocycle_apply, zero_ne_one, one_ne_zero, and_self, and_false, false_and,
      ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero]
  · rw [show g 0 0 + t * g 1 0 - 1 = E 0 0 + t * E 1 0 by rw [← hg00, ← hg10]; ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg t])
  · rw [show (g 0 0 + t * g 1 0) * -t + (g 0 1 + t * g 1 1) =
        E 0 1 + t * E 1 1 - t * E 0 0 - t ^ 2 * E 1 0 by
      rw [← hg00, ← hg01, ← hg10, ← hg11]; ring]
    exact abs_four_term_le h01 h11 h00 h10
  · rw [hg10]; linarith [mul_nonneg (abs_nonneg t) (norm_nonneg E)]
  · rw [show g 1 0 * -t + g 1 1 - 1 = E 1 1 - t * E 1 0 by rw [← hg10, ← hg11]; ring]
    exact (abs_sub _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg t])

end PolynomialShearBound

/-! ### 4. Grid discretization, compact separation, and zero Kolmogorov–Sinai entropy -/

section ZeroKolmogorovSinaiEntropy

open scoped Matrix.Norms.Elementwise

private lemma norm_sl2_inv_eq (g : SL(2, ℝ)) :
    ‖((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)‖ = ‖(g : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
  have hle (u : SL(2, ℝ)) : ‖((u⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤
      ‖(u : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
    rw [Matrix.norm_le_iff (norm_nonneg _)]; intro i j
    have hent (a b : Fin 2) : |u.1 a b| ≤ ‖(u : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
      simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm u.1 (i := a) (j := b)
    rw [Real.norm_eq_abs, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp [hent]
  exact le_antisymm (hle g) (by simpa using hle g⁻¹)

private lemma norm_mul_le_two_mul_norm (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A * B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j; rw [Real.norm_eq_abs, Matrix.mul_apply, Fin.sum_univ_two]
  have hA (a b : Fin 2) : |A a b| ≤ ‖A‖ := by
    simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm A (i := a) (j := b)
  have hB (a b : Fin 2) : |B a b| ≤ ‖B‖ := by
    simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm B (i := a) (j := b)
  calc |A i 0 * B 0 j + A i 1 * B 1 j| ≤ |A i 0| * |B 0 j| + |A i 1| * |B 1 j| := by
        simpa only [abs_mul] using abs_add_le (A i 0 * B 0 j) (A i 1 * B 1 j)
    _ ≤ ‖A‖ * ‖B‖ + ‖A‖ * ‖B‖ := by
          gcongr <;> [exact hA i 0; exact hB 0 j; exact hA i 1; exact hB 1 j]
    _ = 2 * ‖A‖ * ‖B‖ := by ring

private noncomputable def sl2GridIdx (M r : ℝ) (g : SL(2, ℝ)) :
    Fin 2 → Fin 2 → Fin (Nat.floor (2 * M / r) + 1) :=
  fun i j ↦ ⟨min (Nat.floor (2 * M / r)) (Nat.floor ((g.1 i j + M) / r)), by omega⟩

private lemma sl2Grid_conj_lt {M δ s τ : ℝ} {n : ℕ} (hM : 1 ≤ M) (hδ : 0 < δ)
    (hτ : |τ| ≤ (n : ℝ) * |s|) {g₁ g₂ : SL(2, ℝ)}
    (hg₁ : ‖(g₁ : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ M) (hg₂ : ‖(g₂ : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ M)
    (heq : sl2GridIdx M (δ / (2 * M * (1 + (n : ℝ) * |s|) ^ 2)) g₁ =
      sl2GridIdx M (δ / (2 * M * (1 + (n : ℝ) * |s|) ^ 2)) g₂) :
    ‖((sl2LowerHorocycle τ * (g₁ * g₂⁻¹) * (sl2LowerHorocycle τ)⁻¹ : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ) - 1‖ < δ := by
  let r : ℝ := δ / (2 * M * (1 + (n : ℝ) * |s|) ^ 2)
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hr : 0 < r := by positivity
  have hdiff : ‖(g₁ : Matrix (Fin 2) (Fin 2) ℝ) - (g₂ : Matrix (Fin 2) (Fin 2) ℝ)‖ < r := by
    rw [Matrix.norm_lt_iff hr]; intro i j; rw [Matrix.sub_apply, Real.norm_eq_abs]
    have ha₁ : |g₁.1 i j| ≤ ‖(g₁ : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
      simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm g₁.1 (i := i) (j := j)
    have ha₂ : |g₂.1 i j| ≤ ‖(g₂ : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
      simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm g₂.1 (i := i) (j := j)
    have hb₁ := ha₁.trans hg₁; have hb₂ := ha₂.trans hg₂
    have hfl : Nat.floor ((g₁.1 i j + M) / r) = Nat.floor ((g₂.1 i j + M) / r) := by
      have hval := congrArg Fin.val (congrFun (congrFun heq i) j)
      have h1le : (g₁.1 i j + M) / r ≤ 2 * M / r :=
        div_le_div_of_nonneg_right (by linarith [(abs_le.mp hb₁).2]) hr.le
      have h2le : (g₂.1 i j + M) / r ≤ 2 * M / r :=
        div_le_div_of_nonneg_right (by linarith [(abs_le.mp hb₂).2]) hr.le
      dsimp only [sl2GridIdx] at hval
      rwa [min_eq_right (Nat.floor_mono h1le), min_eq_right (Nat.floor_mono h2le)] at hval
    have h1nn : 0 ≤ (g₁.1 i j + M) / r := div_nonneg (by linarith [(abs_le.mp hb₁).1]) hr.le
    have h2nn : 0 ≤ (g₂.1 i j + M) / r := div_nonneg (by linarith [(abs_le.mp hb₂).1]) hr.le
    have hl1 := Nat.floor_le h1nn; have hu1 := Nat.lt_floor_add_one ((g₁.1 i j + M) / r)
    have hl2 := Nat.floor_le h2nn; have hu2 := Nat.lt_floor_add_one ((g₂.1 i j + M) / r)
    rw [← hfl] at hl2 hu2
    have hlt1 : |(g₁.1 i j - g₂.1 i j) / r| < 1 := by
      rw [show (g₁.1 i j - g₂.1 i j) / r = (g₁.1 i j + M) / r - (g₂.1 i j + M) / r by ring]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    rwa [abs_div, abs_of_pos hr, div_lt_one hr] at hlt1
  have hu : ‖((g₁ * g₂⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) - 1‖ <
      δ / (1 + (n : ℝ) * |s|) ^ 2 := by
    have hfac : ((g₁ * g₂⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) - 1 =
        ((g₁ : Matrix (Fin 2) (Fin 2) ℝ) - g₂.1) * (g₂⁻¹ : SL(2, ℝ)).1 := by
      rw [sub_mul, ← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul,
        mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [hfac]
    calc ‖((g₁ : Matrix (Fin 2) (Fin 2) ℝ) - g₂.1) * (g₂⁻¹ : SL(2, ℝ)).1‖
        ≤ 2 * ‖(g₁ : Matrix (Fin 2) (Fin 2) ℝ) - g₂.1‖ * ‖(g₂⁻¹ : SL(2, ℝ)).1‖ :=
          norm_mul_le_two_mul_norm _ _
      _ ≤ 2 * ‖(g₁ : Matrix (Fin 2) (Fin 2) ℝ) - g₂.1‖ * M := by
          rw [norm_sl2_inv_eq]; exact mul_le_mul_of_nonneg_left hg₂ (by positivity)
      _ < 2 * r * M := by nlinarith
      _ = δ / (1 + (n : ℝ) * |s|) ^ 2 := by dsimp only [r]; field_simp
  calc ‖((sl2LowerHorocycle τ * (g₁ * g₂⁻¹) * (sl2LowerHorocycle τ)⁻¹ : SL(2, ℝ)) :
          Matrix (Fin 2) (Fin 2) ℝ) - 1‖
      ≤ (1 + |τ|) ^ 2 * ‖((g₁ * g₂⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) - 1‖ :=
        norm_sl2LowerHorocycle_conj_sub_one_le τ (g₁ * g₂⁻¹)
    _ ≤ (1 + (n : ℝ) * |s|) ^ 2 * ‖((g₁ * g₂⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) - 1‖ :=
        mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg τ]) (norm_nonneg _)
    _ < (1 + (n : ℝ) * |s|) ^ 2 * (δ / (1 + (n : ℝ) * |s|) ^ 2) :=
        mul_lt_mul_of_pos_left hu (by positivity)
    _ = δ := mul_div_cancel₀ δ (by positivity)

private lemma gridCard_le_quadratic {M δ s : ℝ} {n : ℕ} (hM : 1 ≤ M) (hδ : 0 < δ) (hn : 1 ≤ n) :
    ((Nat.floor (2 * M / (δ / (2 * M * (1 + (n : ℝ) * |s|) ^ 2))) + 1 : ℕ) : ℝ) ≤
      (4 * M ^ 2 / δ + 1) * (1 + |s|) ^ 2 * (n : ℝ) ^ 2 := by
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 < δ / (2 * M * (1 + (n : ℝ) * |s|) ^ 2) := by positivity
  have hfl : (Nat.floor (2 * M / (δ / (2 * M * (1 + (n : ℝ) * |s|) ^ 2))) : ℝ) ≤
      (4 * M ^ 2 / δ) * (1 + (n : ℝ) * |s|) ^ 2 :=
    (Nat.floor_le (by positivity)).trans_eq (by field_simp; ring)
  have h1le : (1 : ℝ) ≤ (1 + (n : ℝ) * |s|) ^ 2 :=
    one_le_pow₀ (by linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n) (abs_nonneg s)])
  have hsq : (1 + (n : ℝ) * |s|) ^ 2 ≤ (1 + |s|) ^ 2 * (n : ℝ) ^ 2 := by
    have hlin : 1 + (n : ℝ) * |s| ≤ (1 + |s|) * n := by nlinarith [abs_nonneg s]
    nlinarith [show 0 ≤ 1 + (n : ℝ) * |s| by positivity]
  push_cast
  calc (Nat.floor (2 * M / (δ / (2 * M * (1 + (n : ℝ) * |s|) ^ 2))) : ℝ) + 1
      ≤ (4 * M ^ 2 / δ + 1) * (1 + (n : ℝ) * |s|) ^ 2 := by linarith
    _ ≤ (4 * M ^ 2 / δ + 1) * ((1 + |s|) ^ 2 * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (4 * M ^ 2 / δ + 1) * (1 + |s|) ^ 2 * (n : ℝ) ^ 2 := by ring

private lemma tendsto_log_div_nat :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.rpow_one] using
    (isLittleO_log_rpow_atTop (zero_lt_one : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop

private lemma exists_compact_lift_sl2_quotient {Γ : Subgroup SL(2, ℝ)}
    {C : Set (SL(2, ℝ) ⧸ Γ)} (hC : IsCompact C) :
    ∃ (L : Set SL(2, ℝ)) (M : ℝ), 1 ≤ M ∧ C ⊆ QuotientGroup.mk '' L ∧
      ∀ g ∈ L, ‖(g : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ M := by
  have _ : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) := Pi.locallyCompactSpace_of_finite
  have _ : LocallyCompactSpace SL(2, ℝ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  have hnhds (g : SL(2, ℝ)) : ∃ U K : Set SL(2, ℝ), IsOpen U ∧ IsCompact K ∧ g ∈ U ∧ U ⊆ K := by
    obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds g
    obtain ⟨U, hUK, hUo, hgU⟩ := mem_nhds_iff.mp hKn
    exact ⟨U, K, hUo, hKc, hgU, hUK⟩
  choose U K hUo hKc hgU hUK using hnhds
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun g ↦ QuotientGroup.mk '' U g)
    (fun g ↦ QuotientGroup.isOpenMap_coe _ (hUo g)) fun x _ ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      exact mem_iUnion.mpr ⟨g, g, hgU g, rfl⟩
  let L : Set SL(2, ℝ) := ⋃ g ∈ s, K g
  let f : SL(2, ℝ) → ℝ := fun g ↦ ‖(g : Matrix (Fin 2) (Fin 2) ℝ)‖
  have hf : Continuous f := continuous_norm.comp continuous_subtype_val
  obtain ⟨M₀, hM₀⟩ := ((s.isCompact_biUnion fun g _ ↦ hKc g).image hf).isBounded.subset_closedBall 0
  refine ⟨L, max 1 M₀, le_max_left 1 M₀, hs.trans fun x hx ↦ ?_, fun g hg ↦ ?_⟩
  · obtain ⟨g, hgs, y, hyU, rfl⟩ := mem_iUnion₂.mp hx
    exact ⟨y, mem_iUnion₂.mpr ⟨g, hgs, hUK g hyU⟩, rfl⟩
  · have hmem := hM₀ ⟨g, hg, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hmem
    exact hmem.trans (le_max_right 1 M₀)

private lemma exists_pos_disjoint_smul_of_isCompact {Γ : Subgroup SL(2, ℝ)}
    (hΓ : IsClosed (Γ : Set SL(2, ℝ))) {m : ℕ} {K : Fin m → Set (SL(2, ℝ) ⧸ Γ)}
    (hK : ∀ i, IsCompact (K i)) (hdisj : Pairwise (Disjoint on K)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : SL(2, ℝ), ‖(g : Matrix (Fin 2) (Fin 2) ℝ) - 1‖ < δ →
      ∀ i j : Fin m, i ≠ j → ∀ x ∈ K i, g • x ∉ K j := by
  have _ : IsClosed (Γ : Set SL(2, ℝ)) := hΓ
  have _ : T2Space (SL(2, ℝ) ⧸ Γ) := QuotientGroup.instT2Space
  have hpair (i j : Fin m) : ∃ V : Set SL(2, ℝ), IsOpen V ∧ (1 : SL(2, ℝ)) ∈ V ∧
      (i ≠ j → ∀ g ∈ V, ∀ x ∈ K i, g • x ∉ K j) := by
    by_cases hij : i ≠ j
    · obtain ⟨V, W, hVo, _, h1V, hKW, hVW⟩ := generalized_tube_lemma isCompact_singleton (hK i)
        ((hK j).isClosed.isOpen_compl.preimage continuous_smul) (by
          rintro ⟨g, x⟩ ⟨rfl, hx⟩; change (1 : SL(2, ℝ)) • x ∉ K j; rw [one_smul]
          exact Set.disjoint_left.mp (hdisj hij) hx)
      exact ⟨V, hVo, h1V rfl, fun _ g hg x hx ↦ hVW (show (g, x) ∈ V ×ˢ W from ⟨hg, hKW hx⟩)⟩
    · exact ⟨Set.univ, isOpen_univ, trivial, fun h ↦ absurd h hij⟩
  choose V hVo h1V hVsep using hpair
  obtain ⟨W, hWo, hWV⟩ := isOpen_induced_iff.mp
    (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ hVo i j)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hWo 1
    (show (1 : SL(2, ℝ)) ∈ Subtype.val ⁻¹' W from
      hWV.symm ▸ mem_iInter.mpr fun i ↦ mem_iInter.mpr fun j ↦ h1V i j)
  refine ⟨δ, hδ, fun g hg i j hij x hx ↦ hVsep i j hij g ?_ x hx⟩
  have hgW : (g : Matrix (Fin 2) (Fin 2) ℝ) ∈ W :=
    hball (by simpa [Metric.mem_ball, dist_eq_norm] using hg)
  exact mem_iInter.mp (mem_iInter.mp (hWV ▸ (show g ∈ Subtype.val ⁻¹' W from hgW)) i) j

private lemma card_finset_card_le_le_exp_binaryEntropy {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (n : ℕ) :
    (((Finset.univ.filter fun J : Finset (Fin n) ↦ (J.card : ℝ) ≤ η * n).card : ℕ) : ℝ) ≤
      Real.exp ((n : ℝ) * (Real.negMulLog η + Real.negMulLog (1 - η))) := by
  let H2 : ℝ := Real.negMulLog η + Real.negMulLog (1 - η)
  let S := Finset.univ.filter fun J : Finset (Fin n) ↦ (J.card : ℝ) ≤ η * n
  have h1m : 0 < 1 - η := by linarith
  have hbinom : ∑ J : Finset (Fin n), η ^ J.card * (1 - η) ^ (n - J.card) = 1 := by
    have h := Finset.prod_add (fun _ : Fin n ↦ η) (fun _ : Fin n ↦ 1 - η) Finset.univ
    simp only [add_sub_cancel, Finset.prod_const, one_pow, Finset.powerset_univ,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have hterm : ∀ J ∈ S, Real.exp (-(n : ℝ) * H2) ≤ η ^ J.card * (1 - η) ^ (n - J.card) := by
    intro J hJ
    have hJle : (J.card : ℝ) ≤ η * n := (Finset.mem_filter.mp hJ).2
    have hcard_le : J.card ≤ n := by simpa using J.card_le_univ
    have hlog_le : Real.log (η / (1 - η)) ≤ 0 :=
      Real.log_nonpos (div_nonneg hη0.le h1m.le) ((div_le_one h1m).mpr (by linarith))
    rw [← Real.exp_log (mul_pos (pow_pos hη0 _) (pow_pos h1m _)),
      Real.log_mul (pow_ne_zero _ hη0.ne') (pow_ne_zero _ h1m.ne'), Real.log_pow, Real.log_pow,
      Nat.cast_sub hcard_le]
    refine Real.exp_le_exp.mpr ?_
    have h1 : (J.card : ℝ) * Real.log η + ((n : ℝ) - J.card) * Real.log (1 - η) =
        (n : ℝ) * Real.log (1 - η) + (J.card : ℝ) * Real.log (η / (1 - η)) := by
      rw [Real.log_div hη0.ne' h1m.ne']; ring
    have h2 : -(n : ℝ) * H2 = (n : ℝ) * Real.log (1 - η) + (η * n) * Real.log (η / (1 - η)) := by
      simp only [H2, Real.negMulLog, Real.log_div hη0.ne' h1m.ne']; ring
    rw [h1, h2]; nlinarith
  have hsum : (S.card : ℝ) * Real.exp (-(n : ℝ) * H2) ≤ 1 := calc
    (S.card : ℝ) * Real.exp (-(n : ℝ) * H2)
        = ∑ _J ∈ S, Real.exp (-(n : ℝ) * H2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ J ∈ S, η ^ J.card * (1 - η) ^ (n - J.card) := Finset.sum_le_sum hterm
    _ ≤ ∑ J : Finset (Fin n), η ^ J.card * (1 - η) ^ (n - J.card) :=
          Finset.sum_le_univ_sum_of_nonneg fun J ↦ mul_nonneg (pow_nonneg hη0.le _)
            (pow_nonneg h1m.le _)
    _ = 1 := hbinom
  calc (S.card : ℝ) = ((S.card : ℝ) * Real.exp (-(n : ℝ) * H2)) * Real.exp ((n : ℝ) * H2) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ 1 * Real.exp ((n : ℝ) * H2) := by gcongr
    _ = Real.exp ((n : ℝ) * H2) := one_mul _

private lemma sum_negMulLog_le_add_mul_log {α : Type*} (S : Finset α) (a : α → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) {N : ℝ} (hcard : (S.card : ℝ) ≤ N) :
    ∑ i ∈ S, Real.negMulLog (a i) ≤
      Real.negMulLog (∑ i ∈ S, a i) + (∑ i ∈ S, a i) * Real.log N := by
  set P : ℝ := ∑ i ∈ S, a i
  rcases eq_or_lt_of_le (Finset.sum_nonneg ha) with hPz | hPpos
  · have haz := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hPz.symm
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [haz i hi, Real.negMulLog_zero],
      show P = 0 from hPz.symm, Real.negMulLog_zero, zero_mul, add_zero]
  · have hSne : S.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hPpos
    have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
    have hsplit : ∑ i ∈ S, Real.negMulLog (a i) =
        Real.negMulLog P + P * ∑ i ∈ S, Real.negMulLog (a i / P) := by
      have hpt : ∀ i ∈ S, Real.negMulLog (a i) =
          (a i / P) * Real.negMulLog P + P * Real.negMulLog (a i / P) := fun i _ ↦ by
        conv_lhs => rw [show a i = P * (a i / P) from (mul_div_cancel₀ _ hPpos.ne').symm]
        exact Real.negMulLog_mul _ _
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
        div_self hPpos.ne', one_mul, ← Finset.mul_sum]
    have hj := Real.concaveOn_negMulLog.le_map_sum (t := S) (w := fun _ ↦ (S.card : ℝ)⁻¹)
      (p := fun i ↦ a i / P) (fun _ _ ↦ inv_nonneg.mpr hSpos.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hSpos.ne'])
      fun i hi ↦ div_nonneg (ha i hi) hPpos.le
    simp only [smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div] at hj
    rw [show ∑ i ∈ S, a i = P from rfl, div_self hPpos.ne', mul_one, Real.negMulLog, Real.log_inv,
      neg_mul, mul_neg, neg_neg] at hj
    rw [hsplit]; gcongr
    exact ((mul_le_mul_iff_of_pos_left (inv_pos.mpr hSpos)).mp hj).trans
      (Real.log_le_log hSpos hcard)

private lemma negMulLog_le_one {x : ℝ} (hx : 0 ≤ x) : Real.negMulLog x ≤ 1 := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · rw [Real.negMulLog, neg_mul, ← mul_neg, ← Real.log_inv]
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)) hx
    rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at h; linarith

private lemma condPartitionEntropy_compactApprox_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {K0 : Set X} (hK0 : MeasurableSet K0)
    (hsub : ∀ B ∈ Q.parts, B = K0 ∨ ∃ A ∈ P.parts, B ⊆ A) :
    condPartitionEntropy μ P Q ≤ μ.real K0 * Real.log P.parts.card := by
  classical
  have hsum_parts (B : Set X) (hB : MeasurableSet B) :
      ∑ A ∈ P.parts, μ.real (A ∩ B) = μ.real B := by
    have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by simpa [sup_id_set_eq_sUnion] using P.sup_parts
    have hunion : (⋃ A ∈ P.parts, A ∩ B) = B :=
      Subset.antisymm (iUnion₂_subset fun _ _ ↦ Set.inter_subset_right) fun x hxB ↦
        let ⟨A, hA, hxA⟩ := mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
        mem_iUnion₂.mpr ⟨A, hA, hxA, hxB⟩
    conv_rhs => rw [← hunion]
    exact (measureReal_biUnion_finset (μ := μ) (f := fun A ↦ A ∩ B)
      (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
      fun A hA ↦ (hP A hA).inter hB).symm
  have hsum_inf : partitionEntropy μ (P ⊓ Q) =
      ∑ B ∈ Q.parts, ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B)) := by
    rw [partitionEntropy_def, Finpartition.parts_inf, Set.bot_eq_empty]
    have hdisj :
        ((P.parts ×ˢ Q.parts : Finset (Set X × Set X)) : Set (Set X × Set X)).PairwiseDisjoint
          fun bc ↦ bc.1 ∩ bc.2 := fun bc₁ h₁ bc₂ h₂ hne ↦ by
      rcases ne_or_eq bc₁.1 bc₂.1 with h1 | h1
      · exact (P.disjoint (Finset.mem_product.mp h₁).1 (Finset.mem_product.mp h₂).1 h1).mono
          Set.inter_subset_left Set.inter_subset_left
      · exact (Q.disjoint (Finset.mem_product.mp h₁).2 (Finset.mem_product.mp h₂).2
          fun h2 ↦ hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right
    have heq : ((P.parts ×ˢ Q.parts).image fun bc ↦ bc.1 ∩ bc.2).erase ∅ =
        ((P.parts ×ˢ Q.parts).filter fun bc ↦ bc.1 ∩ bc.2 ≠ ∅).image fun bc ↦ bc.1 ∩ bc.2 := by
      ext C; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨hC, bc, hbc, h⟩ ↦ ⟨bc, ⟨hbc, h ▸ hC⟩, h⟩,
        fun ⟨bc, ⟨hbc, hne⟩, h⟩ ↦ ⟨h ▸ hne, bc, hbc, h⟩⟩
    have hinj : InjOn (fun bc : Set X × Set X ↦ bc.1 ∩ bc.2)
        ↑((P.parts ×ˢ Q.parts).filter fun bc ↦ bc.1 ∩ bc.2 ≠ ∅) := fun bc₁ h₁ bc₂ h₂ h12 ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂; dsimp only at h12; by_contra hne
      have hd : Disjoint (bc₁.1 ∩ bc₁.2) (bc₂.1 ∩ bc₂.2) := hdisj h₁.1 h₂.1 hne
      exact h₁.2 (Set.bot_eq_empty ▸ disjoint_self.mp (h12 ▸ hd))
    rw [heq, Finset.sum_image hinj, Finset.sum_comm, ← Finset.sum_product',
      ← Finset.sum_filter_add_sum_filter_not (P.parts ×ˢ Q.parts) (fun bc ↦ bc.1 ∩ bc.2 ≠ ∅),
      Finset.sum_eq_zero (s := (P.parts ×ˢ Q.parts).filter fun bc ↦ ¬bc.1 ∩ bc.2 ≠ ∅)
        fun bc hbc ↦ by
          rw [Classical.not_not.mp (Finset.mem_filter.mp hbc).2, measureReal_empty,
            Real.negMulLog_zero], add_zero]
  rw [condPartitionEntropy_def, hsum_inf, partitionEntropy_def, ← Finset.sum_sub_distrib]
  have hcard1 : 1 ≤ P.parts.card := (P.parts_nonempty fun h ↦
    one_ne_zero ((measure_univ (μ := μ)).symm.trans
      (by rw [h, Set.bot_eq_empty, measure_empty]))).card_pos
  have hterm_nn : 0 ≤ μ.real K0 * Real.log P.parts.card :=
    mul_nonneg measureReal_nonneg (Real.log_nonneg (by exact_mod_cast hcard1))
  have hterm : ∀ B ∈ Q.parts,
      (∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B))) - Real.negMulLog (μ.real B) ≤
        if B = K0 then μ.real K0 * Real.log P.parts.card else 0 := fun B hB ↦ by
    rcases hsub B hB with hBK0 | ⟨A₀, hA₀, hBA₀⟩
    · simp only [hBK0, ↓reduceIte]
      have h := sum_negMulLog_le_add_mul_log P.parts (fun A ↦ μ.real (A ∩ K0))
        (fun _ _ ↦ measureReal_nonneg) (le_refl (P.parts.card : ℝ))
      rw [hsum_parts K0 hK0] at h; linarith
    · have hsingle :
          ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B)) = Real.negMulLog (μ.real B) := by
        rw [Finset.sum_eq_single A₀]
        · rw [Set.inter_eq_right.mpr hBA₀]
        · intro A hA hne
          have hd : A ∩ B = ∅ :=
            Set.disjoint_iff_inter_eq_empty.mp ((P.disjoint hA hA₀ hne).mono_right hBA₀)
          rw [hd, measureReal_empty, Real.negMulLog_zero]
        · exact fun h ↦ absurd hA₀ h
      rw [hsingle, sub_self]; split_ifs <;> [exact hterm_nn; exact le_rfl]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_ite_eq']; split_ifs <;> [exact le_rfl; exact hterm_nn]

private lemma iterate_sl2LowerHorocycle_smul {Γ : Subgroup SL(2, ℝ)} (s : ℝ) (k : ℕ)
    (x : SL(2, ℝ) ⧸ Γ) :
    (fun y : SL(2, ℝ) ⧸ Γ ↦ sl2LowerHorocycle s • y)^[k] x = sl2LowerHorocycle (k * s) • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, smul_smul, ← sl2LowerHorocycle_add]
    congr 2; push_cast; ring

private lemma partitionEntropy_compactQ_le {Γ : Subgroup SL(2, ℝ)} [MeasurableSpace (SL(2, ℝ) ⧸ Γ)]
    {μ : Measure (SL(2, ℝ) ⧸ Γ)} [IsProbabilityMeasure μ] {s ε δ M : ℝ} {m n : ℕ}
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) (hδ : 0 < δ) (hM1 : 1 ≤ M) (hn : 1 ≤ n)
    {K : Fin m → Set (SL(2, ℝ) ⧸ Γ)} {K0 : Set (SL(2, ℝ) ⧸ Γ)} {L : Set SL(2, ℝ)}
    {qSet : Option (Fin m) → Set (SL(2, ℝ) ⧸ Γ)}
    (hq_eq : ∀ j, qSet j = match j with | none => K0 | some i => K i)
    (hq_disj : Pairwise (Disjoint on qSet)) (hq_cover : (⋃ j, qSet j) = Set.univ)
    (hK0_meas : MeasurableSet K0) (hK0_le : μ.real K0 ≤ ε)
    (hsep : ∀ g : SL(2, ℝ), ‖(g : Matrix (Fin 2) (Fin 2) ℝ) - 1‖ < δ →
      ∀ i j : Fin m, i ≠ j → ∀ x ∈ K i, g • x ∉ K j)
    (hLcov : (⋃ i, K i) ⊆ QuotientGroup.mk '' L)
    (hLbd : ∀ g ∈ L, ‖(g : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ M)
    {Q : Finpartition (Set.univ : Set (SL(2, ℝ) ⧸ Γ))}
    (hQ_parts : ∀ B ∈ Q.parts, ∃ j, qSet j = B) (hQ_meas : ∀ B ∈ Q.parts, MeasurableSet B)
    (hT : MeasurePreserving (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2LowerHorocycle s • x) μ μ) :
    partitionEntropy μ (Q.dynamicalRefinement (fun x ↦ sl2LowerHorocycle s • x) n) / (n : ℝ) ≤
      (Real.negMulLog (Real.sqrt ε) + Real.negMulLog (1 - Real.sqrt ε)) +
        Real.sqrt ε * Real.log (m + 1) +
        (4 * Real.log ((4 * M ^ 2 / δ + 1) * (1 + |s|) ^ 2 * (n : ℝ) ^ 2) + 2) / (n : ℝ) := by
  classical
  let X := SL(2, ℝ) ⧸ Γ; let T : X → X := fun x ↦ sl2LowerHorocycle s • x
  let η : ℝ := Real.sqrt ε
  have hη0 : 0 < η := Real.sqrt_pos.mpr hε0
  have hη_lt : η < 1 / 2 := (Real.sqrt_lt_sqrt hε0.le hε4).trans_eq
    ((Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num))
  let H2 : ℝ := Real.negMulLog η + Real.negMulLog (1 - η)
  let C₀ : ℝ := (4 * M ^ 2 / δ + 1) * (1 + |s|) ^ 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Qn := Q.dynamicalRefinement T n
  let idxOf (x : X) : Option (Fin m) :=
    Classical.choose (mem_iUnion.mp (hq_cover.symm ▸ Set.mem_univ x))
  have hidxOf (x : X) : x ∈ qSet (idxOf x) :=
    Classical.choose_spec (mem_iUnion.mp (hq_cover.symm ▸ Set.mem_univ x))
  have hidxOf_eq {x : X} {j : Option (Fin m)} (hx : x ∈ qSet j) : idxOf x = j := by
    by_contra hne; exact Set.disjoint_left.mp (hq_disj hne) (hidxOf x) hx
  have hpart_const : ∀ C ∈ Qn.parts, ∀ x ∈ C, ∀ y ∈ C, ∀ k : Fin n,
      idxOf (T^[(k : ℕ)] x) = idxOf (T^[(k : ℕ)] y) := fun C hC x hx y hy k ↦ by
    have hant : Antitone (Q.dynamicalRefinement T) := antitone_nat_of_succ_le fun r ↦ by
      rw [Q.dynamicalRefinement_add T r 1, Q.dynamicalRefinement_one]; exact inf_le_left
    have hle : Qn ≤ Q.preimage (T^[(k : ℕ)]) := (hant (Nat.succ_le_of_lt k.isLt)).trans
      (by rw [Q.dynamicalRefinement_add T k.1 1, Q.dynamicalRefinement_one]; exact inf_le_right)
    obtain ⟨D, hD, hCD⟩ := hle hC
    obtain ⟨_, B, hB, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD
    obtain ⟨j, rfl⟩ := hQ_parts B hB
    rw [hidxOf_eq (hCD hx), hidxOf_eq (hCD hy)]
  let rep (C : Set X) : X := if h : C.Nonempty then Classical.choose h else QuotientGroup.mk 1
  have hrep (C : Set X) (hC : C ∈ Qn.parts) : rep C ∈ C := by
    have hne : C.Nonempty := Set.nonempty_iff_ne_empty.mpr (Qn.ne_bot hC)
    dsimp only [rep]; simp only [hne, ↓reduceDIte]
    exact Classical.choose_spec hne
  let word (C : Set X) (k : Fin n) : Option (Fin m) := idxOf (T^[(k : ℕ)] (rep C))
  have hword_mem (C : Set X) (hC : C ∈ Qn.parts) (x : X) (hx : x ∈ C) (k : Fin n) :
      T^[(k : ℕ)] x ∈ qSet (word C k) := by
    dsimp only [word]; rw [hpart_const C hC (rep C) (hrep C hC) x hx k]; exact hidxOf _
  have hword_inj : InjOn word (Qn.parts : Set (Set X)) := fun C₁ hC₁ C₂ hC₂ hweq ↦ by
    have hsame : ∀ r : ℕ, r ≤ n → ∀ x y : X,
        (∀ k : Fin r, idxOf (T^[(k : ℕ)] x) = idxOf (T^[(k : ℕ)] y)) →
        ∀ D ∈ (Q.dynamicalRefinement T r).parts, x ∈ D → y ∈ D := fun r ↦ by
      induction r with
      | zero =>
        intro _ x y _ D hD _; rw [Finpartition.dynamicalRefinement_zero] at hD
        rw [Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hD)]; trivial
      | succ r ih =>
        intro hr x y hxy D hD hxD
        rw [Q.dynamicalRefinement_add T r 1, Q.dynamicalRefinement_one, Finpartition.parts_inf,
          Finset.mem_erase, Finset.mem_image] at hD
        obtain ⟨_, ⟨D₁, D₂⟩, hD12, rfl⟩ := hD; obtain ⟨hD₁, hD₂⟩ := Finset.mem_product.mp hD12
        refine ⟨ih (Nat.le_of_succ_le hr) x y (fun k ↦ hxy ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩)
          D₁ hD₁ hxD.1, ?_⟩
        obtain ⟨_, B, hB, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD₂
        obtain ⟨j, rfl⟩ := hQ_parts B hB
        exact ((hxy ⟨r, Nat.lt_succ_self r⟩).symm.trans (hidxOf_eq hxD.2)) ▸ hidxOf (T^[r] y)
    by_contra hne
    exact Set.disjoint_left.mp (Qn.disjoint hC₁ hC₂ hne)
      (hsame n le_rfl (rep C₁) (rep C₂) (fun k ↦ congrFun hweq k) C₁ hC₁ (hrep C₁ hC₁))
      (hrep C₂ hC₂)
  let badIdx (C : Set X) : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ word C k = none
  let Good := Qn.parts.filter fun C ↦ ((badIdx C).card : ℝ) ≤ η * n
  let Bad := Qn.parts.filter fun C ↦ ¬((badIdx C).card : ℝ) ≤ η * n
  have hQn_meas : ∀ C ∈ Qn.parts, MeasurableSet C := fun _ ↦
    Q.measurableSet_of_mem_dynamicalRefinement hQ_meas hT.measurable n
  have hsum_univ : ∑ C ∈ Qn.parts, μ.real C = 1 := by
    have hsup : (⋃ C ∈ Qn.parts, C) = Set.univ := by simpa [sup_id_set_eq_sUnion] using Qn.sup_parts
    rw [← probReal_univ (μ := μ)]; conv_rhs => rw [← hsup]
    exact (measureReal_biUnion_finset (μ := μ) (fun _ h₁ _ h₂ hne ↦ Qn.disjoint h₁ h₂ hne)
      hQn_meas).symm
  have hP_bad : ∑ C ∈ Bad, μ.real C ≤ η := by
    have hmarkov : (η * n) * ∑ C ∈ Bad, μ.real C ≤ (n : ℝ) * ε := by
      rw [Finset.mul_sum]
      calc ∑ C ∈ Bad, (η * n) * μ.real C
          ≤ ∑ C ∈ Bad, ((badIdx C).card : ℝ) * μ.real C := Finset.sum_le_sum fun C hC ↦
              mul_le_mul_of_nonneg_right
                (lt_of_not_ge (Finset.mem_filter.mp hC).2).le measureReal_nonneg
        _ ≤ ∑ C ∈ Qn.parts, ((badIdx C).card : ℝ) * μ.real C :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
                mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
        _ = ∑ k : Fin n, ∑ C ∈ Qn.parts, if word C k = none then μ.real C else 0 := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun C _ ↦ ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ k : Fin n, μ.real (T^[(k : ℕ)] ⁻¹' K0) := Finset.sum_congr rfl fun k _ ↦ by
              rw [← Finset.sum_filter]
              have hunion : (⋃ C ∈ Qn.parts.filter fun C ↦ word C k = none, C) =
                  T^[(k : ℕ)] ⁻¹' K0 := by
                ext x; simp only [mem_iUnion, Finset.mem_filter, Set.mem_preimage]; constructor
                · rintro ⟨C, ⟨hC, hwk⟩, hxC⟩; simpa [hwk, hq_eq none] using hword_mem C hC x hxC k
                · intro hx0
                  have hsup : (⋃ C ∈ Qn.parts, C) = Set.univ := by
                    simpa [sup_id_set_eq_sUnion] using Qn.sup_parts
                  obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
                  refine ⟨C, ⟨hC, ?_⟩, hxC⟩; by_contra hne
                  exact Set.disjoint_left.mp (hq_disj hne) (hword_mem C hC x hxC k)
                    (by simpa [hq_eq none] using hx0)
              rw [← hunion]
              exact (measureReal_biUnion_finset (μ := μ)
                (fun _ h₁ _ h₂ hne ↦ Qn.disjoint (Finset.mem_filter.mp h₁).1
                  (Finset.mem_filter.mp h₂).1 hne)
                fun C hC ↦ hQn_meas C (Finset.mem_filter.mp hC).1).symm
        _ = ∑ _k : Fin n, μ.real K0 := Finset.sum_congr rfl fun k _ ↦ by
              rw [Measure.real, Measure.real, (hT.iterate (k : ℕ)).measure_preimage
                hK0_meas.nullMeasurableSet]
        _ ≤ (n : ℝ) * ε := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_left hK0_le hn_pos.le
    refine le_of_mul_le_mul_left (hmarkov.trans_eq ?_) (mul_pos hη0 hn_pos)
    rw [show ε = η * η from (Real.mul_self_sqrt hε0.le).symm]; ring
  have hBad_card : (Bad.card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ n := by
    have hcard : Bad.card ≤ Fintype.card (Fin n → Option (Fin m)) :=
      Fintype.card_coe Bad ▸ Fintype.card_le_of_injective (fun C : Bad ↦ word C.1) fun C₁ C₂ h ↦
        Subtype.ext (hword_inj (Finset.mem_filter.mp C₁.2).1 (Finset.mem_filter.mp C₂.2).1 h)
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin] at hcard
    exact_mod_cast hcard
  let rn : ℝ := δ / (2 * M * (1 + (n : ℝ) * |s|) ^ 2)
  let Ngrid : ℕ := Nat.floor (2 * M / rn) + 1
  have hGood_card : (Good.card : ℝ) ≤ Real.exp ((n : ℝ) * H2) * (Ngrid : ℝ) ^ 4 := by
    let Sbad := Finset.univ.filter fun J : Finset (Fin n) ↦ (J.card : ℝ) ≤ η * n
    have hk0_ne (J : Finset (Fin n)) (hJ : J ∈ Sbad) : (Finset.univ \ J).Nonempty := by
      have hJlt : J.card < n := by
        exact_mod_cast ((Finset.mem_filter.mp hJ).2.trans_lt (by nlinarith) : (J.card : ℝ) < n)
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); simp at this; omega
    let k0 (J : Sbad) : Fin n := (Finset.univ \ J.1).min' (hk0_ne J.1 J.2)
    have hlift (C : Good) : ∃ g ∈ L, QuotientGroup.mk g =
        T^[(k0 ⟨badIdx C.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp C.2).2⟩⟩
          : ℕ)] (rep C.1) := by
      let J : Sbad := ⟨badIdx C.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp C.2).2⟩⟩
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp fun h ↦
        (Finset.mem_sdiff.mp (Finset.min'_mem _ (hk0_ne J.1 J.2))).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hmem : T^[(k0 J : ℕ)] (rep C.1) ∈ K i := by
        have hw := hword_mem C.1 (Finset.mem_filter.mp C.2).1
          (rep C.1) (hrep C.1 (Finset.mem_filter.mp C.2).1) (k0 J)
        rw [hi, hq_eq (some i)] at hw; exact hw
      exact hLcov (mem_iUnion.mpr ⟨i, hmem⟩)
    choose gLift hgL hgEq using hlift
    let Φ (C : Good) : Sbad × (Fin 2 → Fin 2 → Fin Ngrid) :=
      (⟨badIdx C.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp C.2).2⟩⟩,
        sl2GridIdx M rn (gLift C))
    have hΦ_inj : Function.Injective Φ := fun C₁ C₂ hΦ ↦ by
      have hJeq : badIdx C₁.1 = badIdx C₂.1 := congrArg (fun p ↦ p.1.1) hΦ
      have hgrid : sl2GridIdx M rn (gLift C₁) = sl2GridIdx M rn (gLift C₂) := congrArg Prod.snd hΦ
      refine Subtype.ext (hword_inj (Finset.mem_filter.mp C₁.2).1 (Finset.mem_filter.mp C₂.2).1 ?_)
      funext k
      by_cases hk : k ∈ badIdx C₁.1
      · have hk2 : k ∈ badIdx C₂.1 := hJeq ▸ hk
        rw [(Finset.mem_filter.mp hk).2, (Finset.mem_filter.mp hk2).2]
      · have hk2 : k ∉ badIdx C₂.1 := hJeq ▸ hk
        obtain ⟨i₁, hi₁⟩ := Option.ne_none_iff_exists'.mp fun h ↦
          hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        obtain ⟨i₂, hi₂⟩ := Option.ne_none_iff_exists'.mp fun h ↦
          hk2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [hi₁, hi₂]; congr 1
        let J₁ : Sbad := ⟨badIdx C₁.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp C₁.2).2⟩⟩
        let J₂ : Sbad := ⟨badIdx C₂.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp C₂.2).2⟩⟩
        have hk0_eq : k0 J₁ = k0 J₂ := congrArg k0 (Subtype.ext hJeq)
        let τ : ℝ := ((k : ℝ) - (k0 J₁ : ℝ)) * s
        have hτ : |τ| ≤ (n : ℝ) * |s| := by
          rw [abs_mul]; refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg s)
          · linarith [Nat.cast_nonneg (α := ℝ) (k : ℕ), Nat.cast_lt (α := ℝ).mpr (k0 J₁).isLt]
          · linarith [Nat.cast_nonneg (α := ℝ) (k0 J₁ : ℕ), Nat.cast_lt (α := ℝ).mpr k.isLt]
        have hconj_lt := sl2Grid_conj_lt hM1 hδ hτ (hLbd _ (hgL C₁)) (hLbd _ (hgL C₂)) hgrid
        have hshift (C : Good) (J : Sbad) (hJ : k0 J = k0 J₁) :
            T^[(k : ℕ)] (rep C.1) = sl2LowerHorocycle τ • T^[(k0 J : ℕ)] (rep C.1) := by
          dsimp only [T]; rw [iterate_sl2LowerHorocycle_smul, iterate_sl2LowerHorocycle_smul,
            smul_smul, ← sl2LowerHorocycle_add]; congr 2; rw [hJ]; dsimp only [τ]; ring
        have hx1_eq : T^[(k : ℕ)] (rep C₁.1) =
            (sl2LowerHorocycle τ * (gLift C₁ * (gLift C₂)⁻¹) * (sl2LowerHorocycle τ)⁻¹) •
              T^[(k : ℕ)] (rep C₂.1) := by
          rw [hshift C₁ J₁ rfl, hshift C₂ J₂ hk0_eq.symm, ← hgEq C₁, ← hgEq C₂]
          change sl2LowerHorocycle τ • (QuotientGroup.mk (gLift C₁) : X) =
            (sl2LowerHorocycle τ * (gLift C₁ * (gLift C₂)⁻¹) * (sl2LowerHorocycle τ)⁻¹) •
              (sl2LowerHorocycle τ • (QuotientGroup.mk (gLift C₂) : X))
          rw [smul_smul]; change QuotientGroup.mk (sl2LowerHorocycle τ * gLift C₁) =
            QuotientGroup.mk ((sl2LowerHorocycle τ * (gLift C₁ * (gLift C₂)⁻¹) *
              (sl2LowerHorocycle τ)⁻¹ * sl2LowerHorocycle τ) * gLift C₂)
          congr 1; group
        have hx1_mem : T^[(k : ℕ)] (rep C₁.1) ∈ K i₁ := by
          simpa [hi₁, hq_eq (some i₁)] using hword_mem C₁.1 (Finset.mem_filter.mp C₁.2).1
            (rep C₁.1) (hrep C₁.1 (Finset.mem_filter.mp C₁.2).1) k
        have hx2_mem : T^[(k : ℕ)] (rep C₂.1) ∈ K i₂ := by
          simpa [hi₂, hq_eq (some i₂)] using hword_mem C₂.1 (Finset.mem_filter.mp C₂.2).1
            (rep C₂.1) (hrep C₂.1 (Finset.mem_filter.mp C₂.2).1) k
        by_contra hne_i
        exact hsep _ hconj_lt i₂ i₁ (Ne.symm hne_i) _ hx2_mem (hx1_eq ▸ hx1_mem)
    have hcard_le := Fintype.card_le_of_injective Φ hΦ_inj
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hcard_le
    have hcardR : (Good.card : ℝ) ≤ (Sbad.card : ℝ) * (Ngrid : ℝ) ^ 4 := by
      have h1 : (Good.card : ℝ) ≤ (Sbad.card : ℝ) * ((Ngrid : ℝ) ^ 2) ^ 2 := by
        exact_mod_cast hcard_le
      simpa [← pow_mul] using h1
    exact hcardR.trans (mul_le_mul_of_nonneg_right
      (card_finset_card_le_le_exp_binaryEntropy hη0 hη_lt.le n) (by positivity))
  have hH2_nn : 0 ≤ H2 := add_nonneg (Real.negMulLog_nonneg hη0.le (by linarith))
    (Real.negMulLog_nonneg (by linarith) (by linarith))
  have hNg1 : (1 : ℝ) ≤ Ngrid := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hGood_sum1 : ∑ C ∈ Good, μ.real C ≤ 1 := hsum_univ ▸
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ measureReal_nonneg
  have hG_ent := sum_negMulLog_le_add_mul_log Good (fun C ↦ μ.real C)
    (fun _ _ ↦ measureReal_nonneg) hGood_card
  have hB_ent := sum_negMulLog_le_add_mul_log Bad (fun C ↦ μ.real C)
    (fun _ _ ↦ measureReal_nonneg) hBad_card
  have hG_log : Real.log (Real.exp ((n : ℝ) * H2) * (Ngrid : ℝ) ^ 4) ≤
      (n : ℝ) * H2 + 4 * Real.log (C₀ * (n : ℝ) ^ 2) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero 4 (by linarith)), Real.log_exp, Real.log_pow]
    push_cast
    gcongr
    exact gridCard_le_quadratic (s := s) hM1 hδ hn
  have hG_bound : ∑ C ∈ Good, Real.negMulLog (μ.real C) ≤
      (n : ℝ) * H2 + 4 * Real.log (C₀ * (n : ℝ) ^ 2) + 1 := by
    have hnn : 0 ≤ Real.log (Real.exp ((n : ℝ) * H2) * (Ngrid : ℝ) ^ 4) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le
        (Real.one_le_exp (mul_nonneg hn_pos.le hH2_nn)) (one_le_pow₀ hNg1))
    have h1 := mul_le_mul_of_nonneg_right hGood_sum1 hnn
    have h2 := negMulLog_le_one
      (Finset.sum_nonneg (s := Good) fun C _ ↦ measureReal_nonneg (μ := μ) (s := C))
    linarith
  have hB_bound : ∑ C ∈ Bad, Real.negMulLog (μ.real C) ≤ η * ((n : ℝ) * Real.log (m + 1)) + 1 := by
    rw [Real.log_pow, show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; rfl] at hB_ent
    have h1 := mul_le_mul_of_nonneg_right hP_bad
      (mul_nonneg hn_pos.le (Real.log_nonneg (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1)))
    have h2 := negMulLog_le_one
      (Finset.sum_nonneg (s := Bad) fun C _ ↦ measureReal_nonneg (μ := μ) (s := C))
    linarith
  have hsplit_Qn : partitionEntropy μ Qn =
      (∑ C ∈ Good, Real.negMulLog (μ.real C)) + (∑ C ∈ Bad, Real.negMulLog (μ.real C)) := by
    rw [partitionEntropy_def, Finset.sum_filter_add_sum_filter_not]
  rw [div_le_iff₀ hn_pos]
  calc partitionEntropy μ Qn ≤ (n : ℝ) * H2 + η * ((n : ℝ) * Real.log (m + 1)) +
          (4 * Real.log (C₀ * (n : ℝ) ^ 2) + 2) := by linarith
    _ = (H2 + η * Real.log (m + 1) + (4 * Real.log (C₀ * (n : ℝ) ^ 2) + 2) / (n : ℝ)) *
          (n : ℝ) := by field_simp

private lemma dynamicalPartitionEntropy_sl2LowerHorocycle_le {Γ : Subgroup SL(2, ℝ)}
    (hΓ : IsClosed (Γ : Set SL(2, ℝ))) [MeasurableSpace (SL(2, ℝ) ⧸ Γ)]
    [BorelSpace (SL(2, ℝ) ⧸ Γ)] {μ : Measure (SL(2, ℝ) ⧸ Γ)} [IsProbabilityMeasure μ]
    {s : ℝ} (hT : MeasurePreserving (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2LowerHorocycle s • x) μ μ)
    {P : Finpartition (Set.univ : Set (SL(2, ℝ) ⧸ Γ))} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    dynamicalPartitionEntropy (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2LowerHorocycle s • x) μ P ≤
      (Real.negMulLog (Real.sqrt ε) + Real.negMulLog (1 - Real.sqrt ε)) +
        Real.sqrt ε * Real.log (P.parts.card + 1) + ε * Real.log P.parts.card := by
  classical
  let X := SL(2, ℝ) ⧸ Γ
  obtain ⟨_, _, _, _, _, _⟩ := sl2Quotient_instances hΓ
  have _ : μ.InnerRegularCompactLTTop := innerRegularCompactLTTop_of_lc μ
  let m : ℕ := P.parts.card
  have hm_pos : 0 < m := (P.parts_nonempty fun h ↦
    one_ne_zero ((measure_univ (μ := μ)).symm.trans
      (by rw [h, Set.bot_eq_empty, measure_empty]))).card_pos
  have hm_posR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  let eP : Fin m ≃ P.parts := (Fintype.equivFinOfCardEq (Fintype.card_coe P.parts)).symm
  let A (i : Fin m) : Set X := (eP i).1
  have hA_disj : Pairwise (Disjoint on A) := fun i j hij ↦
    P.disjoint (eP i).2 (eP j).2 fun heq ↦ hij (eP.injective (Subtype.ext heq))
  have hA_cover : (⋃ i : Fin m, A i) = Set.univ := by
    have hsup : (⋃ B ∈ P.parts, B) = Set.univ := by simpa [sup_id_set_eq_sUnion] using P.sup_parts
    ext x; refine ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ ?_⟩
    obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
    exact mem_iUnion.mpr ⟨eP.symm ⟨B, hB⟩, by simpa [A] using hxB⟩
  have hKex (i : Fin m) : ∃ K : Set X, K ⊆ A i ∧ IsCompact K ∧
      μ (A i \ K) < ENNReal.ofReal (ε / m) := by
    obtain ⟨K, hKA, hKc, hlt⟩ := (hP (A i) (eP i).2).exists_isCompact_lt_add (μ := μ)
      (measure_ne_top μ _) (ENNReal.ofReal_pos.mpr (div_pos hε0 hm_posR)).ne'
    refine ⟨K, hKA, hKc, ?_⟩
    rw [measure_sdiff hKA hKc.isClosed.measurableSet.nullMeasurableSet (measure_ne_top μ _)]
    exact ENNReal.sub_lt_of_lt_add (measure_mono hKA) (by rwa [add_comm])
  choose K hKA hKc hKdiff using hKex
  have hK_disj : Pairwise (Disjoint on K) := fun i j hij ↦ (hA_disj hij).mono (hKA i) (hKA j)
  let K0 : Set X := (⋃ i : Fin m, K i)ᶜ
  have hK0_meas : MeasurableSet K0 :=
    (MeasurableSet.iUnion fun i ↦ (hKc i).isClosed.measurableSet).compl
  have hK0_le : μ.real K0 ≤ ε := by
    have hμ0 : μ K0 ≤ ENNReal.ofReal ε := calc
      μ K0 ≤ μ (⋃ i : Fin m, A i \ K i) := measure_mono fun x hx ↦ by
            obtain ⟨i, hi⟩ := mem_iUnion.mp (hA_cover.symm ▸ Set.mem_univ x)
            exact mem_iUnion.mpr ⟨i, hi, fun hxK ↦ hx (mem_iUnion.mpr ⟨i, hxK⟩)⟩
      _ ≤ ∑ i : Fin m, μ (A i \ K i) := measure_iUnion_fintype_le μ _
      _ ≤ ∑ _i : Fin m, ENNReal.ofReal (ε / m) := Finset.sum_le_sum fun i _ ↦ (hKdiff i).le
      _ = ENNReal.ofReal ε := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hm_posR.le,
              mul_div_cancel₀ _ hm_posR.ne']
    rw [Measure.real, ← ENNReal.toReal_ofReal hε0.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ0
  let qSet (j : Option (Fin m)) : Set X := match j with | none => K0 | some i => K i
  have hq_meas (j : Option (Fin m)) : MeasurableSet (qSet j) := by
    cases j with | none => exact hK0_meas | some i => exact (hKc i).isClosed.measurableSet
  have hq_disj : Pairwise (Disjoint on qSet) := fun j₁ j₂ hne ↦ by
    cases j₁ <;> cases j₂
    · exact absurd rfl hne
    · exact Set.disjoint_left.mpr fun _ hx0 hxK ↦ hx0 (mem_iUnion.mpr ⟨_, hxK⟩)
    · exact Set.disjoint_right.mpr fun _ hx0 hxK ↦ hx0 (mem_iUnion.mpr ⟨_, hxK⟩)
    · exact hK_disj fun h ↦ hne (congrArg some h)
  have hq_cover : (⋃ j : Option (Fin m), qSet j) = Set.univ := by
    ext x; refine ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ ?_⟩
    by_cases hx : x ∈ ⋃ i : Fin m, K i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx; exact mem_iUnion.mpr ⟨some i, hi⟩
    · exact mem_iUnion.mpr ⟨none, hx⟩
  let Q : Finpartition (Set.univ : Set X) := Finpartition.ofErase (Finset.univ.image qSet)
    (Finset.supIndep_iff_pairwiseDisjoint.mpr fun s hs t ht hst ↦ by
      obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
      obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
      exact hq_disj fun h ↦ hst (by rw [h]))
    (by
      rw [Finset.sup_id_set_eq_sUnion, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.sUnion_range]; exact hq_cover)
  have hQ_parts (B : Set X) (hB : B ∈ Q.parts) : ∃ j, qSet j = B := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hB).2; exact ⟨j, rfl⟩
  have hQ_meas (B : Set X) (hB : B ∈ Q.parts) : MeasurableSet B := by
    obtain ⟨j, rfl⟩ := hQ_parts B hB; exact hq_meas j
  have hcond : condPartitionEntropy μ P Q ≤ ε * Real.log m :=
    (condPartitionEntropy_compactApprox_le hP hK0_meas fun B hB ↦ by
      obtain ⟨j, rfl⟩ := hQ_parts B hB
      cases j with | none => exact Or.inl rfl | some i => exact Or.inr ⟨A i, (eP i).2, hKA i⟩).trans
      (mul_le_mul_of_nonneg_right hK0_le (Real.log_nonneg (by exact_mod_cast hm_pos)))
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_disjoint_smul_of_isCompact hΓ hKc hK_disj
  obtain ⟨L, M, hM1, hLcov, hLbd⟩ := exists_compact_lift_sl2_quotient (isCompact_iUnion hKc)
  let C₀ : ℝ := (4 * M ^ 2 / δ + 1) * (1 + |s|) ^ 2
  have hC0_pos : 0 < C₀ := by positivity
  have hlog_lim : Tendsto (fun n : ℕ ↦ (4 * Real.log (C₀ * (n : ℝ) ^ 2) + 2) / (n : ℝ))
      atTop (𝓝 0) := by
    have hsum := (tendsto_log_div_nat.const_mul 8).add
      (tendsto_const_nhds (x := 4 * Real.log C₀ + 2).div_atTop tendsto_natCast_atTop_atTop)
    rw [mul_zero, add_zero] at hsum
    refine hsum.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only; rw [Real.log_mul hC0_pos.ne' (pow_ne_zero 2 hn0.ne'), Real.log_pow]; push_cast; ring
  have hQ_ent : dynamicalPartitionEntropy (fun x : X ↦ sl2LowerHorocycle s • x) μ Q ≤
      (Real.negMulLog (Real.sqrt ε) + Real.negMulLog (1 - Real.sqrt ε)) +
        Real.sqrt ε * Real.log (m + 1) :=
    le_of_tendsto_of_tendsto (hT.tendsto_partitionEntropy_div hQ_meas)
      (by simpa using tendsto_const_nhds.add hlog_lim)
      ((eventually_ge_atTop 1).mono fun n hn ↦
        partitionEntropy_compactQ_le hε0 hε4 hδ hM1 hn (fun _ ↦ rfl) hq_disj hq_cover
          hK0_meas hK0_le hsep hLcov hLbd hQ_parts hQ_meas hT)
  exact (hT.dynamicalPartitionEntropy_le_add hQ_meas hP).trans (by linarith [hQ_ent, hcond])

/-- **Zero Kolmogorov–Sinai entropy of lower horocycle maps**: for any closed subgroup
$\Gamma \le \mathrm{SL}(2, \mathbb{R})$, any $s \in \mathbb{R}$, and any invariant Borel
probability measure $\mu$ on $\mathrm{SL}(2, \mathbb{R}) / \Gamma$, $h_\mu(u^-(s)) = 0$. -/
theorem kolmogorovSinaiEntropy_sl2LowerHorocycle_eq_zero
    {Γ : Subgroup SL(2, ℝ)} (hΓ : IsClosed (Γ : Set SL(2, ℝ)))
    [MeasurableSpace (SL(2, ℝ) ⧸ Γ)] [BorelSpace (SL(2, ℝ) ⧸ Γ)]
    {μ : Measure (SL(2, ℝ) ⧸ Γ)} [IsProbabilityMeasure μ] {s : ℝ}
    (hT : MeasurePreserving (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2LowerHorocycle s • x) μ μ) :
    kolmogorovSinaiEntropy (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2LowerHorocycle s • x) μ = 0 := by
  rw [kolmogorovSinaiEntropy_def]
  refine le_antisymm (iSup₂_le fun P hP ↦ ?_) bot_le
  suffices h0 : dynamicalPartitionEntropy (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2LowerHorocycle s • x) μ P ≤ 0
    by exact (ENNReal.ofReal_eq_zero.mpr h0).le
  let f (ε : ℝ) : ℝ := (Real.negMulLog (Real.sqrt ε) + Real.negMulLog (1 - Real.sqrt ε)) +
    Real.sqrt ε * Real.log (P.parts.card + 1) + ε * Real.log P.parts.card
  have hf_cont : Continuous f :=
    ((Real.continuous_negMulLog.comp Real.continuous_sqrt).add
      (Real.continuous_negMulLog.comp (continuous_const.sub Real.continuous_sqrt))).add
      (Real.continuous_sqrt.mul continuous_const) |>.add (continuous_id.mul continuous_const)
  have hlim : Tendsto (fun k : ℕ ↦ f (1 / (5 * ((k : ℝ) + 1)))) atTop (𝓝 0) := by
    have hseq : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (5 * ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (5 : ℝ)
      rw [zero_div] at h
      exact h.congr fun k ↦ by field_simp
    have hf0 : f 0 = 0 := by simp [f]
    simpa only [Function.comp_def, hf0] using (hf_cont.tendsto 0).comp hseq
  refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ ?_)
  exact dynamicalPartitionEntropy_sl2LowerHorocycle_le hΓ hT hP (by positivity) (by
    rw [one_div_lt_one_div (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) k])

/-- **Zero Kolmogorov–Sinai entropy of upper horocycle maps**: for any closed subgroup
$\Gamma \le \mathrm{SL}(2, \mathbb{R})$, any $s \in \mathbb{R}$, and any invariant Borel
probability measure $\mu$ on $\mathrm{SL}(2, \mathbb{R}) / \Gamma$, $h_\mu(u^+(s)) = 0$. -/
theorem kolmogorovSinaiEntropy_sl2UpperHorocycle_eq_zero
    {Γ : Subgroup SL(2, ℝ)} (hΓ : IsClosed (Γ : Set SL(2, ℝ)))
    [MeasurableSpace (SL(2, ℝ) ⧸ Γ)] [BorelSpace (SL(2, ℝ) ⧸ Γ)]
    {μ : Measure (SL(2, ℝ) ⧸ Γ)} [IsProbabilityMeasure μ] {s : ℝ}
    (hT : MeasurePreserving (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2UpperHorocycle s • x) μ μ) :
    kolmogorovSinaiEntropy (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2UpperHorocycle s • x) μ = 0 := by
  let e : (SL(2, ℝ) ⧸ Γ) ≃ᵐ (SL(2, ℝ) ⧸ Γ) := (Homeomorph.smul sl2WeylElement).toMeasurableEquiv
  let ν : Measure (SL(2, ℝ) ⧸ Γ) := Measure.map e μ
  have _ : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hconj : Function.Semiconj e (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2UpperHorocycle s • x)
      (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2LowerHorocycle (-s) • x) := fun x ↦ by
    change sl2WeylElement • (sl2UpperHorocycle s • x) =
      sl2LowerHorocycle (-s) • (sl2WeylElement • x)
    rw [smul_smul, smul_smul, ← sl2WeylElement_conj_sl2UpperHorocycle s, mul_assoc,
      inv_mul_cancel, mul_one]
  have hS : MeasurePreserving (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2LowerHorocycle (-s) • x) ν ν := by
    refine ⟨(continuous_const_smul _).measurable, ?_⟩
    rw [show ν = Measure.map e μ from rfl, Measure.map_map (continuous_const_smul _).measurable
      e.measurable, show (fun x ↦ sl2LowerHorocycle (-s) • x) ∘ e =
        e ∘ (fun x ↦ sl2UpperHorocycle s • x) from funext fun x ↦ (hconj x).symm,
      ← Measure.map_map e.measurable hT.measurable, hT.map_eq]
  rw [hT.kolmogorovSinaiEntropy_congr_equiv hS ⟨e.measurable, rfl⟩ hconj]
  exact kolmogorovSinaiEntropy_sl2LowerHorocycle_eq_zero hΓ hS

end ZeroKolmogorovSinaiEntropy

/-! ### 5. Zero topological entropy on compact invariant subsets -/

section ZeroTopologicalEntropy

open scoped Matrix.Norms.Elementwise

/-- **Zero topological entropy of lower horocycle maps on compact invariant subsets**: for any
subgroup $\Gamma \le \mathrm{SL}(2, \mathbb{R})$, any $s \in \mathbb{R}$, and any nonempty compact
$u^-(s)$-invariant subset $K \subseteq \mathrm{SL}(2, \mathbb{R}) / \Gamma$, `akmEntropy`
vanishes. -/
theorem akmEntropy_sl2LowerHorocycle_eq_zero
    {Γ : Subgroup SL(2, ℝ)} {s : ℝ} {K : Set (SL(2, ℝ) ⧸ Γ)}
    (hKne : K.Nonempty) (hKc : IsCompact K)
    (hKinv : MapsTo (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2LowerHorocycle s • x) K K) :
    akmEntropy (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2LowerHorocycle s • x) K = 0 := by
  classical
  let T : SL(2, ℝ) ⧸ Γ → SL(2, ℝ) ⧸ Γ := fun x ↦ sl2LowerHorocycle s • x
  have h0_le : (0 : EReal) ≤ akmEntropy T K := by
    rw [akmEntropy_def]
    refine le_iSup₂_of_le ({Set.univ} : Set (Set (SL(2, ℝ) ⧸ Γ))) (isOpenCover_singleton_univ K) ?_
    rw [akmCoverEntropy_def]
    exact (ExpGrowth.expGrowthSup_const one_ne_zero ENNReal.one_ne_top).symm.trans_le
      (ExpGrowth.expGrowthSup_monotone fun n ↦ by
        rw [← ENat.toENNReal_one]; exact ENat.toENNReal_mono (one_le_subcoverMincard_iff.mpr hKne))
  refine le_antisymm ?_ h0_le
  rw [akmEntropy_def]; refine iSup₂_le fun U hU ↦ ?_
  have hpt (x : K) : ∃ A ∈ U, ∃ V : Set SL(2, ℝ), ∃ O : Set (SL(2, ℝ) ⧸ Γ),
      IsOpen V ∧ IsOpen O ∧ (1 : SL(2, ℝ)) ∈ V ∧ x.1 ∈ O ∧ ∀ g ∈ V, ∀ y ∈ O, g • y ∈ A := by
    obtain ⟨A, hAU, hxA⟩ := mem_sUnion.mp (hU.isSetCover x.2)
    obtain ⟨V, O, hVo, hOo, h1V, hxO, hsub⟩ :=
      isOpen_prod_iff.mp ((hU.isOpen hAU).preimage (continuous_smul (M := SL(2, ℝ))))
        (1 : SL(2, ℝ)) x.1 (by simpa [one_smul] using hxA)
    exact ⟨A, hAU, V, O, hVo, hOo, h1V, hxO,
      fun g hg y hy ↦ hsub (show (g, y) ∈ V ×ˢ O from ⟨hg, hy⟩)⟩
  let pick (x : K) := Classical.choose (hpt x)
  have hpick (x : K) := Classical.choose_spec (hpt x)
  choose V O hVo hOo h1V hxO hVO using fun x : K ↦ (hpick x).2
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun x : K ↦ O x) hOo fun y hy ↦
    mem_iUnion.mpr ⟨⟨y, hy⟩, hxO ⟨y, hy⟩⟩
  obtain ⟨W, hWo, hWV⟩ := isOpen_induced_iff.mp (isOpen_biInter_finset (s := t) fun x _ ↦ hVo x)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hWo 1
    (show (1 : SL(2, ℝ)) ∈ Subtype.val ⁻¹' W from hWV.symm ▸ mem_iInter₂.mpr fun x _ ↦ h1V x)
  have hlebU (y : SL(2, ℝ) ⧸ Γ) (hy : y ∈ K) : ∃ A ∈ U,
      ∀ g : SL(2, ℝ), ‖(g : Matrix (Fin 2) (Fin 2) ℝ) - 1‖ < δ → g • y ∈ A := by
    obtain ⟨x, hxt, hyO⟩ := mem_iUnion₂.mp (ht hy)
    refine ⟨pick x, (hpick x).1, fun g hg ↦ hVO x g ?_ y hyO⟩
    have hgW : (g : Matrix (Fin 2) (Fin 2) ℝ) ∈ W :=
      hball (by simpa [Metric.mem_ball, dist_eq_norm] using hg)
    exact mem_iInter₂.mp (hWV ▸ (show g ∈ Subtype.val ⁻¹' W from hgW)) x hxt
  obtain ⟨L, M, hM1, hLcov, hLbd⟩ := exists_compact_lift_sl2_quotient hKc
  let C₀ : ℝ := (4 * M ^ 2 / δ + 1) * (1 + |s|) ^ 2
  have hC0_pos : 0 < C₀ := by positivity
  have hC0_ge1 : 1 ≤ C₀ := one_le_mul_of_one_le_of_one_le
    (by linarith [show 0 ≤ 4 * M ^ 2 / δ by positivity]) (one_le_pow₀ (by linarith [abs_nonneg s]))
  rw [akmCoverEntropy_def]
  have hpoly (n : ℕ) : (subcoverMincard K (dynSetCover T U n) : ℝ≥0∞) ≤
      ENNReal.ofReal ((C₀ * max 1 (n : ℝ) ^ 2) ^ 4) := by
    cases n with
    | zero =>
      have h0 : subcoverMincard K (dynSetCover T U 0) ≤ 1 := by
        rw [dynSetCover_zero]
        exact subcoverMincard_le_card (G := {Set.univ}) (by simp) (by simp)
      refine (show (subcoverMincard K (dynSetCover T U 0) : ℝ≥0∞) ≤ 1 by exact_mod_cast h0).trans ?_
      rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
      simpa using one_le_pow₀ (n := 4) hC0_ge1
    | succ m =>
      let rn : ℝ := δ / (2 * M * (1 + ((m + 1 : ℕ) : ℝ) * |s|) ^ 2)
      let Ngrid : ℕ := Nat.floor (2 * M / rn) + 1
      let Idx := Fin 2 → Fin 2 → Fin Ngrid
      let active : Finset Idx := Finset.univ.filter fun c : Idx ↦
        ∃ g ∈ L, (QuotientGroup.mk g : SL(2, ℝ) ⧸ Γ) ∈ K ∧ sl2GridIdx M rn g = c
      have hcell (c : active) : ∃ E ∈ dynSetCover T U (m + 1),
          ∀ g ∈ L, sl2GridIdx M rn g = c.1 → (QuotientGroup.mk g : SL(2, ℝ) ⧸ Γ) ∈ E := by
        obtain ⟨gc, hgcL, hgcK, hgcIdx⟩ := (Finset.mem_filter.mp c.2).2
        choose Ak hAkU hAk using fun k : Fin (m + 1) ↦ hlebU _ (hKinv.iterate (k : ℕ) hgcK)
        refine ⟨⋂ k : Fin (m + 1), T^[(k : ℕ)] ⁻¹' Ak k,
          (mem_dynSetCover_succ_iff (T := T)).mpr ⟨Ak, hAkU, rfl⟩, fun g hgL hgIdx ↦
          mem_iInter.mpr fun k ↦ ?_⟩
        have hk_le : |((k : ℕ) : ℝ) * s| ≤ ((m + 1 : ℕ) : ℝ) * |s| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt k.isLt)) (abs_nonneg s)
        have hconj_lt := sl2Grid_conj_lt hM1 hδ hk_le (hLbd _ hgL) (hLbd _ hgcL)
          (hgIdx.trans hgcIdx.symm)
        have hpt_eq : T^[(k : ℕ)] (QuotientGroup.mk g) =
            (sl2LowerHorocycle ((k : ℕ) * s) * (g * gc⁻¹) *
              (sl2LowerHorocycle ((k : ℕ) * s))⁻¹) • T^[(k : ℕ)] (QuotientGroup.mk gc) := by
          dsimp only [T]; rw [iterate_sl2LowerHorocycle_smul, iterate_sl2LowerHorocycle_smul,
            smul_smul]
          change QuotientGroup.mk (sl2LowerHorocycle ((k : ℕ) * s) * g) =
            QuotientGroup.mk ((sl2LowerHorocycle ((k : ℕ) * s) * (g * gc⁻¹) *
              (sl2LowerHorocycle ((k : ℕ) * s))⁻¹ * sl2LowerHorocycle ((k : ℕ) * s)) * gc)
          congr 1; group
        exact Set.mem_preimage.mpr (hpt_eq ▸ hAk k _ hconj_lt)
      choose E hEU hEcov using hcell
      let G : Finset (Set (SL(2, ℝ) ⧸ Γ)) := Finset.univ.image E
      have hGU : (G : Set (Set (SL(2, ℝ) ⧸ Γ))) ⊆ dynSetCover T U (m + 1) := by
        rintro _ hmem; obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hmem; exact hEU c
      have hKG : K ⊆ ⋃ A ∈ G, A := fun x hxK ↦ by
        obtain ⟨g, hgL, rfl⟩ := hLcov hxK
        have hc : sl2GridIdx M rn g ∈ active :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hgL, hxK, rfl⟩
        exact mem_iUnion₂.mpr ⟨E ⟨sl2GridIdx M rn g, hc⟩,
          Finset.mem_image.mpr ⟨⟨sl2GridIdx M rn g, hc⟩, Finset.mem_univ _, rfl⟩,
          hEcov ⟨sl2GridIdx M rn g, hc⟩ g hgL rfl⟩
      have hcard_le : G.card ≤ Ngrid ^ 4 := calc
        G.card ≤ active.card := (Finset.card_image_le).trans_eq (by simp)
        _ ≤ Fintype.card Idx := Finset.card_le_univ active
        _ = Ngrid ^ 4 := by simp [Idx, ← pow_mul]
      have hmax : max 1 ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast Nat.succ_pos m)
      have hsub_le : (subcoverMincard K (dynSetCover T U (m + 1)) : ℝ≥0∞) ≤ (G.card : ℝ≥0∞) := by
        exact_mod_cast subcoverMincard_le_card hGU hKG
      have hNg : (Ngrid : ℝ) ≤ C₀ * ((m + 1 : ℕ) : ℝ) ^ 2 :=
        gridCard_le_quadratic (s := s) hM1 hδ (Nat.succ_pos m)
      refine hsub_le.trans ?_
      rw [← ENNReal.ofReal_natCast, hmax]
      refine ENNReal.ofReal_le_ofReal ((Nat.cast_le.mpr hcard_le).trans ?_)
      rw [Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hNg 4
  have hlim0 : Tendsto (fun n : ℕ ↦
      (ENNReal.log (ENNReal.ofReal ((C₀ * max 1 (n : ℝ) ^ 2) ^ 4)) : EReal) / (n : EReal))
      atTop (𝓝 (0 : EReal)) := by
    have hreal : Tendsto (fun n : ℕ ↦ (4 * Real.log C₀ + 8 * Real.log (n : ℝ)) / (n : ℝ))
        atTop (𝓝 0) := by
      have hsum := (tendsto_const_nhds (x := 4 * Real.log C₀).div_atTop
        tendsto_natCast_atTop_atTop).add (tendsto_log_div_nat.const_mul 8)
      rw [mul_zero, add_zero] at hsum; exact hsum.congr fun n ↦ by ring
    refine (EReal.tendsto_coe.mpr hreal).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : 0 < (C₀ * max 1 (n : ℝ) ^ 2) ^ 4 := by positivity
    dsimp only; rw [ENNReal.log_ofReal_of_pos hpos, max_eq_right hn1, Real.log_pow,
      Real.log_mul hC0_pos.ne' (pow_ne_zero 2 (by linarith)), Real.log_pow]
    have hreal_eq : (4 * Real.log C₀ + 8 * Real.log (n : ℝ)) / (n : ℝ) =
        ((4 : ℕ) * (Real.log C₀ + (2 : ℕ) * Real.log (n : ℝ))) / (n : ℝ) := by push_cast; ring
    rw [hreal_eq, EReal.coe_div]; rfl
  exact (ExpGrowth.expGrowthSup_monotone hpoly).trans_eq hlim0.limsup_eq

/-- **Zero topological entropy of upper horocycle maps on compact invariant subsets**: for any
subgroup $\Gamma \le \mathrm{SL}(2, \mathbb{R})$, any $s \in \mathbb{R}$, and any nonempty compact
$u^+(s)$-invariant subset $K \subseteq \mathrm{SL}(2, \mathbb{R}) / \Gamma$, `akmEntropy`
vanishes. -/
theorem akmEntropy_sl2UpperHorocycle_eq_zero
    {Γ : Subgroup SL(2, ℝ)} {s : ℝ} {K : Set (SL(2, ℝ) ⧸ Γ)}
    (hKne : K.Nonempty) (hKc : IsCompact K)
    (hKinv : MapsTo (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2UpperHorocycle s • x) K K) :
    akmEntropy (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2UpperHorocycle s • x) K = 0 := by
  let φ : (SL(2, ℝ) ⧸ Γ) ≃ₜ (SL(2, ℝ) ⧸ Γ) := Homeomorph.smul sl2WeylElement
  have hconj : Function.Semiconj φ (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2UpperHorocycle s • x)
      (fun x : SL(2, ℝ) ⧸ Γ ↦ sl2LowerHorocycle (-s) • x) := fun x ↦ by
    change sl2WeylElement • (sl2UpperHorocycle s • x) =
      sl2LowerHorocycle (-s) • (sl2WeylElement • x)
    rw [smul_smul, smul_smul, ← sl2WeylElement_conj_sl2UpperHorocycle s, mul_assoc,
      inv_mul_cancel, mul_one]
  rw [← akmEntropy_image_homeomorph φ hconj K]
  exact akmEntropy_sl2LowerHorocycle_eq_zero (hKne.image φ) (hKc.image φ.continuous)
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨sl2UpperHorocycle s • x, hKinv hx, hconj x⟩)

end ZeroTopologicalEntropy

/-! ### 6. Non-vacuity witnesses on $\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$ -/

section ModularWitnesses

/-- The integer lower horocycle shear $u^-(1)$ belongs to $\mathrm{SL}(2, \mathbb{Z})$. -/
theorem sl2LowerHorocycle_one_mem_specialLinearIntSubgroup :
    sl2LowerHorocycle 1 ∈ specialLinearIntSubgroup 2 := by
  refine (mem_specialLinearIntSubgroup_iff _).mpr ?_
  let l1Z : SL(2, ℤ) := ⟨Matrix.of ![![1, 0], ![1, 1]], by rw [Matrix.det_fin_two]; norm_num⟩
  refine ⟨l1Z, Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
  rw [Matrix.SpecialLinearGroup.map_apply_coe]; fin_cases i <;> fin_cases j <;> simp [l1Z]

/-- Concrete witness on $\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$: the Dirac
measure at $1 \cdot \mathrm{SL}(2, \mathbb{Z})$ is preserved by $u^-(1)$ with zero KS entropy. -/
theorem kolmogorovSinaiEntropy_sl2LowerHorocycle_one_dirac_eq_zero :
    kolmogorovSinaiEntropy
      (fun x : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 ↦ sl2LowerHorocycle 1 • x)
      (Measure.dirac (QuotientGroup.mk 1)) = 0 := by
  obtain ⟨_, _, _, _, _, _⟩ := sl2Quotient_instances (isClosed_specialLinearIntSubgroup 2)
  have hfix : sl2LowerHorocycle 1 •
      (QuotientGroup.mk 1 : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) = QuotientGroup.mk 1 := by
    change QuotientGroup.mk (sl2LowerHorocycle 1 * 1) =
      (QuotientGroup.mk 1 : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2)
    rw [mul_one, QuotientGroup.eq, mul_one]
    exact (specialLinearIntSubgroup 2).inv_mem sl2LowerHorocycle_one_mem_specialLinearIntSubgroup
  have hmp : MeasurePreserving
      (fun x : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 ↦ sl2LowerHorocycle 1 • x)
      (Measure.dirac (QuotientGroup.mk 1)) (Measure.dirac (QuotientGroup.mk 1)) :=
    ⟨(continuous_const_smul _).measurable, by
      rw [Measure.map_dirac' (continuous_const_smul _).measurable, hfix]⟩
  exact kolmogorovSinaiEntropy_sl2LowerHorocycle_eq_zero (isClosed_specialLinearIntSubgroup 2) hmp

/-- Nontrivial two-point witness on $\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$:
a non-Dirac probability measure preserved by $u^-(1/2)$ with zero KS entropy. -/
theorem exists_nontrivial_twoPoint_kolmogorovSinaiEntropy_sl2LowerHorocycle_eq_zero :
    ∃ μ : Measure (SL(2, ℝ) ⧸ specialLinearIntSubgroup 2),
      IsProbabilityMeasure μ ∧ (∀ x, μ ≠ Measure.dirac x) ∧
      MeasurePreserving
        (fun x : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 ↦ sl2LowerHorocycle (1 / 2) • x) μ μ ∧
      kolmogorovSinaiEntropy
        (fun x : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 ↦ sl2LowerHorocycle (1 / 2) • x) μ = 0 := by
  obtain ⟨_, _, _, _, _, _⟩ := sl2Quotient_instances (isClosed_specialLinearIntSubgroup 2)
  let X := SL(2, ℝ) ⧸ specialLinearIntSubgroup 2
  let x₀ : X := QuotientGroup.mk 1
  let x₁ : X := QuotientGroup.mk (sl2LowerHorocycle (1 / 2))
  have hne : x₀ ≠ x₁ := fun h ↦ by
    obtain ⟨γ, hγ⟩ := (mem_specialLinearIntSubgroup_iff _).mp
      (by simpa [x₀, x₁] using QuotientGroup.eq.mp h)
    have h10 : (γ.1 1 0 : ℝ) = 1 / 2 := by
      simpa [Matrix.SpecialLinearGroup.map_apply_coe] using
        congrArg (fun M : SL(2, ℝ) ↦ M.1 1 0) hγ
    have h0 : (0 : ℤ) < γ.1 1 0 := by exact_mod_cast (by linarith : (0 : ℝ) < (γ.1 1 0 : ℝ))
    have h1 : γ.1 1 0 < (1 : ℤ) := by exact_mod_cast (by linarith : (γ.1 1 0 : ℝ) < 1)
    omega
  let T : X → X := fun x ↦ sl2LowerHorocycle (1 / 2) • x
  have hT0 : T x₀ = x₁ := by
    change QuotientGroup.mk (sl2LowerHorocycle (1 / 2) * 1) = x₁; rw [mul_one]
  have hT1 : T x₁ = x₀ := by
    change QuotientGroup.mk (sl2LowerHorocycle (1 / 2) * sl2LowerHorocycle (1 / 2)) = x₀
    rw [← sl2LowerHorocycle_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, QuotientGroup.eq,
      mul_one]
    exact (specialLinearIntSubgroup 2).inv_mem sl2LowerHorocycle_one_mem_specialLinearIntSubgroup
  let μ : Measure X := (2⁻¹ : ℝ≥0∞) • (Measure.dirac x₀ + Measure.dirac x₁)
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [← two_mul, mul_one, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  have hnot_dirac : ∀ x : X, μ ≠ Measure.dirac x := fun x heq ↦ by
    have hval := congrArg (fun ν : Measure X ↦ ν {x}) heq
    rw [Measure.dirac_apply' x (measurableSet_singleton x), indicator_of_mem (mem_singleton x),
      Pi.one_apply] at hval
    have hle : μ {x} ≤ 2⁻¹ := by
      simp only [μ, smul_apply, add_apply, Measure.dirac_apply' _ (measurableSet_singleton x),
        smul_eq_mul]
      by_cases hx0 : x = x₀
      · subst hx0; simp [hne.symm]
      · by_cases hx1 : x = x₁
        · subst hx1; simp [hne]
        · simp [indicator_of_notMem (fun h ↦ hx0 (mem_singleton_iff.mp h).symm),
            indicator_of_notMem (fun h ↦ hx1 (mem_singleton_iff.mp h).symm)]
    exact absurd (hval.symm.trans_le hle) (not_le_of_gt (ENNReal.inv_lt_one.mpr (by norm_num)))
  have hm : Measurable T := (continuous_const_smul _).measurable
  have hmp : MeasurePreserving T μ μ := ⟨hm, by
    rw [show μ = (2⁻¹ : ℝ≥0∞) • (Measure.dirac x₀ + Measure.dirac x₁) from rfl,
      Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm, Measure.map_dirac' hm x₀,
      Measure.map_dirac' hm x₁, hT0, hT1, add_comm]⟩
  exact ⟨μ, hprob, hnot_dirac, hmp,
    kolmogorovSinaiEntropy_sl2LowerHorocycle_eq_zero (isClosed_specialLinearIntSubgroup 2) hmp⟩

end ModularWitnesses

end Dynamics
