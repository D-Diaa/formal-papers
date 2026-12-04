module

public import PaperLib.MeasureTheory.Integral.PettisDunford

/-!
# Pettis Measurability, Strongly Borel Maps, and Contractive Group Representations

This module establishes the general real normed-space Pettis measurability theorem without
completeness or second-countability assumptions, relates strong measurability to almost-everywhere
finitely strongly measurable functions on $\sigma$-finite measure spaces, introduces weakly Borel
and strongly Borel vector-valued maps on topological spaces, proves continuity and Borel/continuous
precomposition closure, and deduces one- and two-variable Bochner integrability for contractive
strongly Borel group representations on finite-measure subsets.

## Main declarations

- `MeasureTheory.stronglyMeasurable_iff_isWeaklyMeasurable_and_isSeparable_range`,
  `MeasureTheory.StronglyMeasurable.isWeaklyMeasurable`,
  `MeasureTheory.stronglyMeasurable_iff_isWeaklyMeasurable_of_separableSpace`
- `MeasureTheory.StronglyMeasurable.aefinStronglyMeasurable_of_sigmaFinite`,
  `MeasureTheory.AEFinStronglyMeasurable.exists_stronglyMeasurable_ae_eq`,
  `MeasureTheory.AEFinStronglyMeasurable.aestronglyMeasurable`,
  `MeasureTheory.StronglyMeasurable.aestronglyMeasurable_of_ae_eq`,
  `MeasureTheory.aefinStronglyMeasurable_iff_exists_stronglyMeasurable_ae_eq`,
  `MeasureTheory.aefinStronglyMeasurable_iff_aestronglyMeasurable`
- `MeasureTheory.IsWeaklyBorel`, `MeasureTheory.IsStronglyBorel`,
  `MeasureTheory.isStronglyBorel_iff_stronglyMeasurable_borel`,
  `MeasureTheory.IsStronglyBorel.stronglyMeasurable`,
  `MeasureTheory.IsStronglyBorel.aestronglyMeasurable`,
  `MeasureTheory.isStronglyBorel_iff_stronglyMeasurable_of_borelSpace`,
  `MeasureTheory.isStronglyBorel_of_discrete`
- `Continuous.isStronglyBorel`, `Continuous.stronglyMeasurable_of_separableSpace`,
  `MeasureTheory.IsStronglyBorel.comp_borel`, `MeasureTheory.IsStronglyBorel.comp_continuous`
- `MeasureTheory.integrableOn_rep_inv_of_isStronglyBorel`,
  `MeasureTheory.integrable_indicator_rep_inv_of_isStronglyBorel`,
  `MeasureTheory.integrableOn_rep_mul_inv_prod_of_isStronglyBorel`,
  `MeasureTheory.integrable_indicator_rep_mul_inv_prod_of_isStronglyBorel`
- `MeasureTheory.isStronglyBorel_id_real`, `MeasureTheory.not_isStronglyBorel_lpSingleReal`,
  `MeasureTheory.lpSingleTwoReal`, `MeasureTheory.isWeaklyBorel_lpSingleTwoReal`,
  `MeasureTheory.not_isStronglyBorel_lpSingleTwoReal`,
  `MeasureTheory.not_isWeaklyBorel_id_top`, `MeasureTheory.exists_not_isWeaklyBorel_real`
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section PettisMeasurability

variable {Ω B : Type*} [MeasurableSpace Ω] [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Every strongly measurable map into a real normed space is weakly measurable. -/
theorem StronglyMeasurable.isWeaklyMeasurable {f : Ω → B} (hf : StronglyMeasurable f) :
    IsWeaklyMeasurable f :=
  isWeaklyMeasurable_iff.mpr fun φ ↦ (φ.continuous.comp_stronglyMeasurable hf).measurable

/-- **Normed-space Pettis measurability theorem**: a map $f : \Omega \to B$ into a real normed space
is strongly measurable if and only if it is weakly measurable and has separable range. -/
theorem stronglyMeasurable_iff_isWeaklyMeasurable_and_isSeparable_range {f : Ω → B} :
    StronglyMeasurable f ↔ IsWeaklyMeasurable f ∧ IsSeparable (Set.range f) := by
  refine ⟨fun hf ↦ ⟨hf.isWeaklyMeasurable, hf.isSeparable_range⟩, fun ⟨hw, hsep⟩ ↦ ?_⟩
  borelize B
  rw [stronglyMeasurable_iff_measurable_separable]
  refine ⟨?_, hsep⟩
  obtain ⟨D, hD_cnt, hD_clos⟩ := hsep
  let E : Set B := (fun p : B × B ↦ p.1 - p.2) '' (D ×ˢ D)
  have hE_cnt : E.Countable := (hD_cnt.prod hD_cnt).image _
  have : Countable D := hD_cnt.to_subtype
  have : Countable E := hE_cnt.to_subtype
  choose φ hφ_norm hφ_eq using fun e : E ↦ exists_norm_le_one_apply_eq_norm (e : B)
  have hnorm_eq : ∀ (ω : Ω) (d : D),
      ENNReal.ofReal ‖f ω - (d : B)‖ = ⨆ e : E, ENNReal.ofReal (φ e (f ω - (d : B))) := by
    intro ω d
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
      (iSup_le fun e ↦ ENNReal.ofReal_le_ofReal ?_)
    · have hε2 : 0 < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.mpr hε)
      obtain ⟨d', hd', hdist⟩ :=
        Metric.mem_closure_iff.mp (hD_clos (mem_range_self ω)) ((ε : ℝ) / 2) hε2
      let e : E := ⟨d' - (d : B), ⟨(d', (d : B)), ⟨hd', d.2⟩, rfl⟩⟩
      have he_val : (e : B) = d' - (d : B) := rfl
      have hsub : f ω - (d : B) = (e : B) + (f ω - d') := by rw [he_val]; abel
      have hφ_eval : φ e (f ω - (d : B)) = ‖d' - (d : B)‖ + φ e (f ω - d') := by
        rw [hsub, map_add, hφ_eq e, he_val]
      have hφ_err : -‖f ω - d'‖ ≤ φ e (f ω - d') := by
        have habs : |φ e (f ω - d')| ≤ ‖f ω - d'‖ := by
          simpa only [Real.norm_eq_abs, one_mul] using
            (φ e).le_of_opNorm_le (hφ_norm e) (f ω - d')
        exact neg_le_of_abs_le habs
      have htri : ‖f ω - (d : B)‖ ≤ ‖f ω - d'‖ + ‖d' - (d : B)‖ :=
        norm_sub_le_norm_sub_add_norm_sub (f ω) d' (d : B)
      rw [dist_eq_norm] at hdist
      have hbound : ‖f ω - (d : B)‖ ≤ φ e (f ω - (d : B)) + (ε : ℝ) := by linarith
      calc
        ENNReal.ofReal ‖f ω - (d : B)‖
            ≤ ENNReal.ofReal (φ e (f ω - (d : B)) + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hbound
        _ ≤ ENNReal.ofReal (φ e (f ω - (d : B))) + ENNReal.ofReal (ε : ℝ) :=
            ENNReal.ofReal_add_le
        _ ≤ (⨆ e' : E, ENNReal.ofReal (φ e' (f ω - (d : B)))) + ε := by
            rw [ENNReal.ofReal_coe_nnreal]
            gcongr
            exact le_iSup (fun e' : E ↦ ENNReal.ofReal (φ e' (f ω - (d : B)))) e
    · exact (le_abs_self _).trans
        ((Real.norm_eq_abs _).symm.trans_le
          (by simpa only [one_mul] using (φ e).le_of_opNorm_le (hφ_norm e) (f ω - (d : B))))
  have hmeas_dist : ∀ d : D, Measurable (fun ω ↦ ENNReal.ofReal ‖f ω - (d : B)‖) := by
    intro d
    have hfun : (fun ω ↦ ENNReal.ofReal ‖f ω - (d : B)‖) =
        fun ω ↦ ⨆ e : E, ENNReal.ofReal (φ e (f ω - (d : B))) :=
      funext fun ω ↦ hnorm_eq ω d
    rw [hfun]
    refine Measurable.iSup fun e ↦ ENNReal.measurable_ofReal.comp ?_
    have h_sub : (fun ω ↦ φ e (f ω - (d : B))) = fun ω ↦ φ e (f ω) - φ e (d : B) :=
      funext fun ω ↦ map_sub (φ e) (f ω) (d : B)
    rw [h_sub]
    exact ((isWeaklyMeasurable_iff.mp hw) (φ e)).sub measurable_const
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpre : f ⁻¹' U =
      ⋃ (d : D) (q : {q : ℚ // 0 < q ∧ Metric.ball (d : B) (q : ℝ) ⊆ U}),
        {ω : Ω | ENNReal.ofReal ‖f ω - (d : B)‖ < ENNReal.ofReal (q.1 : ℝ)} := by
    ext ω
    simp only [mem_preimage, mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun hω ↦ ?_, ?_⟩
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (f ω) hω
      obtain ⟨q, hq0, hqr⟩ := exists_rat_btwn (half_pos hr)
      have hq0_real : (0 : ℝ) < (q : ℝ) := by simpa only [Rat.cast_zero] using hq0
      have hq_pos : (0 : ℚ) < q := Rat.cast_pos.mp hq0_real
      obtain ⟨d, hd, hfd⟩ := Metric.mem_closure_iff.mp (hD_clos (mem_range_self ω)) (q : ℝ) hq0_real
      have hsub_U : Metric.ball d (q : ℝ) ⊆ U := fun y hy ↦ hball <| by
        rw [Metric.mem_ball] at hy ⊢
        calc
          dist y (f ω) ≤ dist y d + dist (f ω) d := dist_triangle_right y (f ω) d
          _ < (q : ℝ) + (q : ℝ) := add_lt_add hy hfd
          _ < r := by linarith
      refine ⟨⟨d, hd⟩, ⟨q, hq_pos, hsub_U⟩, ?_⟩
      rw [ENNReal.ofReal_lt_ofReal_iff hq0_real, ← dist_eq_norm]
      exact hfd
    · rintro ⟨d, q, hlt⟩
      have hq_real : 0 < (q.1 : ℝ) := Rat.cast_pos.mpr q.2.1
      rw [ENNReal.ofReal_lt_ofReal_iff hq_real, ← dist_eq_norm] at hlt
      exact q.2.2 hlt
  rw [hpre]
  exact MeasurableSet.iUnion fun d ↦ MeasurableSet.iUnion fun q ↦
    measurableSet_lt (hmeas_dist d) measurable_const

/-- Into a separable real normed space, strong measurability is equivalent to weak measurability. -/
theorem stronglyMeasurable_iff_isWeaklyMeasurable_of_separableSpace [SeparableSpace B]
    {f : Ω → B} : StronglyMeasurable f ↔ IsWeaklyMeasurable f :=
  stronglyMeasurable_iff_isWeaklyMeasurable_and_isSeparable_range.trans
    (and_iff_left (IsSeparable.of_separableSpace (Set.range f)))

end PettisMeasurability

section SigmaFiniteAEFinStronglyMeasurable

variable {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [TopologicalSpace B]

/-- If $g : \Omega \to B$ is strongly measurable and $f =^{\mathrm{ae}}_\mu g$, then $f$ is
$\mu$-almost everywhere strongly measurable. -/
theorem StronglyMeasurable.aestronglyMeasurable_of_ae_eq {f g : Ω → B}
    (hg : StronglyMeasurable g) (hfg : f =ᵐ[μ] g) : AEStronglyMeasurable f μ :=
  ⟨g, hg, hfg⟩

section Zero

variable [Zero B]

/-- On a $\sigma$-finite measure space, every strongly measurable function is $\mu$-almost
everywhere finitely strongly measurable. -/
theorem StronglyMeasurable.aefinStronglyMeasurable_of_sigmaFinite [SigmaFinite μ] {f : Ω → B}
    (hf : StronglyMeasurable f) : AEFinStronglyMeasurable f μ :=
  (hf.finStronglyMeasurable μ).aefinStronglyMeasurable

/-- Every $\mu$-almost everywhere finitely strongly measurable function agrees $\mu$-almost
everywhere with a strongly measurable function. -/
theorem AEFinStronglyMeasurable.exists_stronglyMeasurable_ae_eq {f : Ω → B}
    (hf : AEFinStronglyMeasurable f μ) : ∃ g : Ω → B, StronglyMeasurable g ∧ f =ᵐ[μ] g :=
  ⟨hf.mk f, hf.finStronglyMeasurable_mk.stronglyMeasurable, hf.ae_eq_mk⟩

/-- Every $\mu$-almost everywhere finitely strongly measurable function is $\mu$-almost everywhere
strongly measurable. -/
lemma AEFinStronglyMeasurable.aestronglyMeasurable {f : Ω → B}
    (hf : AEFinStronglyMeasurable f μ) : AEStronglyMeasurable f μ := by
  rcases hf.exists_stronglyMeasurable_ae_eq with ⟨g, hg, hfg⟩
  exact ⟨g, hg, hfg⟩

/-- On a $\sigma$-finite measure space, `AEFinStronglyMeasurable f μ` holds if and only if $f$
agrees $\mu$-almost everywhere with a strongly measurable function. -/
theorem aefinStronglyMeasurable_iff_exists_stronglyMeasurable_ae_eq [SigmaFinite μ] {f : Ω → B} :
    AEFinStronglyMeasurable f μ ↔ ∃ g : Ω → B, StronglyMeasurable g ∧ f =ᵐ[μ] g :=
  ⟨AEFinStronglyMeasurable.exists_stronglyMeasurable_ae_eq,
    fun ⟨g, hg, hfg⟩ ↦ ⟨g, hg.finStronglyMeasurable μ, hfg⟩⟩

/-- On a $\sigma$-finite measure space, `AEFinStronglyMeasurable f μ` is equivalent to
`AEStronglyMeasurable f μ`. -/
theorem aefinStronglyMeasurable_iff_aestronglyMeasurable [SigmaFinite μ] {f : Ω → B} :
    AEFinStronglyMeasurable f μ ↔ AEStronglyMeasurable f μ :=
  aefinStronglyMeasurable_iff_exists_stronglyMeasurable_ae_eq

end Zero

end SigmaFiniteAEFinStronglyMeasurable

section WeaklyAndStronglyBorel

variable {G B : Type*} [TopologicalSpace G] [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A map $f : G \to B$ from a topological space $G$ into a real normed space $B$ is weakly Borel if
$g \mapsto \varphi(f(g))$ is Borel measurable on $G$ for every $\varphi \in B^*$. -/
def IsWeaklyBorel (f : G → B) : Prop :=
  ∀ φ : StrongDual ℝ B, Measurable[borel G] (fun g ↦ φ (f g))

/-- Definitional characterization of `IsWeaklyBorel`. -/
lemma isWeaklyBorel_def (f : G → B) :
    IsWeaklyBorel f ↔ ∀ φ : StrongDual ℝ B, Measurable[borel G] (fun g ↦ φ (f g)) := Iff.rfl

@[simp, grind =] lemma isWeaklyBorel_iff {f : G → B} :
    IsWeaklyBorel f ↔ ∀ φ : StrongDual ℝ B, Measurable[borel G] (fun g ↦ φ (f g)) := Iff.rfl

/-- `IsWeaklyBorel f` coincides with `IsWeaklyMeasurable f` with respect to `borel G`. -/
lemma isWeaklyBorel_iff_isWeaklyMeasurable_borel {f : G → B} :
    IsWeaklyBorel f ↔ @IsWeaklyMeasurable G B (borel G) _ _ f := by
  rw [isWeaklyBorel_iff, @isWeaklyMeasurable_iff G B (borel G) _ _]

/-- A map $f : G \to B$ from a topological space $G$ into a real normed space $B$ is strongly Borel
if it is weakly Borel and its range is separable in $B$. -/
def IsStronglyBorel (f : G → B) : Prop :=
  IsWeaklyBorel f ∧ IsSeparable (Set.range f)

/-- Definitional characterization of `IsStronglyBorel`. -/
lemma isStronglyBorel_def (f : G → B) :
    IsStronglyBorel f ↔ IsWeaklyBorel f ∧ IsSeparable (Set.range f) := Iff.rfl

@[simp, grind =] lemma isStronglyBorel_iff {f : G → B} :
    IsStronglyBorel f ↔ IsWeaklyBorel f ∧ IsSeparable (Set.range f) := Iff.rfl

/-- Every strongly Borel map is weakly Borel. -/
lemma IsStronglyBorel.isWeaklyBorel {f : G → B} (hf : IsStronglyBorel f) : IsWeaklyBorel f := hf.1

/-- Every strongly Borel map has separable range. -/
lemma IsStronglyBorel.isSeparable_range {f : G → B} (hf : IsStronglyBorel f) :
    IsSeparable (Set.range f) := hf.2

/-- A map $f : G \to B$ into a real normed space is strongly Borel if and only if it is strongly
measurable with respect to `borel G`. -/
theorem isStronglyBorel_iff_stronglyMeasurable_borel {f : G → B} :
    IsStronglyBorel f ↔ StronglyMeasurable[borel G] f := by
  rw [isStronglyBorel_iff, isWeaklyBorel_iff_isWeaklyMeasurable_borel,
    @stronglyMeasurable_iff_isWeaklyMeasurable_and_isSeparable_range G B (borel G) _ _]

/-- When all open sets in $G$ are measurable, every weakly Borel map is weakly measurable. -/
theorem IsWeaklyBorel.isWeaklyMeasurable [MeasurableSpace G] [OpensMeasurableSpace G] {f : G → B}
    (hf : IsWeaklyBorel f) : IsWeaklyMeasurable f :=
  isWeaklyMeasurable_iff.mpr fun φ ↦ (hf φ).mono OpensMeasurableSpace.borel_le le_rfl

/-- On a Borel space $G$, `IsWeaklyBorel f` is equivalent to `IsWeaklyMeasurable f`. -/
theorem isWeaklyBorel_iff_isWeaklyMeasurable_of_borelSpace [MeasurableSpace G] [BorelSpace G]
    {f : G → B} : IsWeaklyBorel f ↔ IsWeaklyMeasurable f := by
  rw [isWeaklyBorel_iff, isWeaklyMeasurable_iff, BorelSpace.measurable_eq (α := G)]

/-- When all open sets in $G$ are measurable, every strongly Borel map is strongly measurable. -/
theorem IsStronglyBorel.stronglyMeasurable [MeasurableSpace G] [OpensMeasurableSpace G] {f : G → B}
    (hf : IsStronglyBorel f) : StronglyMeasurable f :=
  (isStronglyBorel_iff_stronglyMeasurable_borel.mp hf).mono OpensMeasurableSpace.borel_le

/-- When all open sets in $G$ are measurable, every strongly Borel map is $\mu$-almost everywhere
strongly measurable for any measure $\mu$ on $G$. -/
theorem IsStronglyBorel.aestronglyMeasurable [MeasurableSpace G] [OpensMeasurableSpace G]
    {μ : Measure G} {f : G → B} (hf : IsStronglyBorel f) : AEStronglyMeasurable f μ :=
  hf.stronglyMeasurable.aestronglyMeasurable

/-- When all open sets in $G$ are measurable and $\mu$ is $\sigma$-finite, every strongly Borel map
is $\mu$-almost everywhere finitely strongly measurable. -/
theorem IsStronglyBorel.aefinStronglyMeasurable_of_sigmaFinite [MeasurableSpace G]
    [OpensMeasurableSpace G] {μ : Measure G} [SigmaFinite μ] {f : G → B}
    (hf : IsStronglyBorel f) : AEFinStronglyMeasurable f μ :=
  hf.stronglyMeasurable.aefinStronglyMeasurable_of_sigmaFinite

/-- On a Borel space $G$, `IsStronglyBorel f` is equivalent to `StronglyMeasurable f`. -/
theorem isStronglyBorel_iff_stronglyMeasurable_of_borelSpace [MeasurableSpace G] [BorelSpace G]
    {f : G → B} : IsStronglyBorel f ↔ StronglyMeasurable f := by
  rw [isStronglyBorel_iff_stronglyMeasurable_borel, BorelSpace.measurable_eq (α := G)]

/-- On a countable discrete space $G$, every map $f : G \to B$ is strongly Borel. -/
theorem isStronglyBorel_of_discrete [Countable G] [DiscreteTopology G] (f : G → B) :
    IsStronglyBorel f :=
  ⟨fun φ ↦ BorelSpace.measurable_eq (α := ℝ) ▸
    (continuous_of_discreteTopology (f := fun g ↦ φ (f g))).borel_measurable,
    (Set.countable_range f).isSeparable⟩

/-- Every constant map $G \to B$ is weakly Borel. -/
lemma isWeaklyBorel_const (b : B) : IsWeaklyBorel (fun _ : G ↦ b) :=
  fun _ ↦ @measurable_const ℝ G _ (borel G) _

/-- Every constant map $G \to B$ is strongly Borel. -/
lemma isStronglyBorel_const (b : B) : IsStronglyBorel (fun _ : G ↦ b) :=
  isStronglyBorel_iff_stronglyMeasurable_borel.mpr (@stronglyMeasurable_const G B (borel G) _ b)

/-- The zero map $G \to B$ is weakly Borel. -/
lemma isWeaklyBorel_zero : IsWeaklyBorel (0 : G → B) := isWeaklyBorel_const 0

/-- The zero map $G \to B$ is strongly Borel. -/
lemma isStronglyBorel_zero : IsStronglyBorel (0 : G → B) := isStronglyBorel_const 0

/-- Addition preserves `IsWeaklyBorel`. -/
lemma IsWeaklyBorel.add {f₁ f₂ : G → B} (hf₁ : IsWeaklyBorel f₁) (hf₂ : IsWeaklyBorel f₂) :
    IsWeaklyBorel (f₁ + f₂) := fun φ ↦ by
  let : MeasurableSpace G := borel G
  have h : (fun g ↦ φ ((f₁ + f₂) g)) = fun g ↦ φ (f₁ g) + φ (f₂ g) :=
    funext fun g ↦ map_add φ (f₁ g) (f₂ g)
  rw [h]
  exact (hf₁ φ).add (hf₂ φ)

/-- Addition preserves `IsStronglyBorel`. -/
lemma IsStronglyBorel.add {f₁ f₂ : G → B} (hf₁ : IsStronglyBorel f₁) (hf₂ : IsStronglyBorel f₂) :
    IsStronglyBorel (f₁ + f₂) :=
  isStronglyBorel_iff_stronglyMeasurable_borel.mpr
    ((isStronglyBorel_iff_stronglyMeasurable_borel.mp hf₁).add
      (isStronglyBorel_iff_stronglyMeasurable_borel.mp hf₂))

/-- Negation preserves `IsWeaklyBorel`. -/
lemma IsWeaklyBorel.neg {f : G → B} (hf : IsWeaklyBorel f) : IsWeaklyBorel (-f) := fun φ ↦ by
  let : MeasurableSpace G := borel G
  have h : (fun g ↦ φ ((-f) g)) = fun g ↦ -φ (f g) := funext fun g ↦ map_neg φ (f g)
  rw [h]
  exact (hf φ).neg

/-- Negation preserves `IsStronglyBorel`. -/
lemma IsStronglyBorel.neg {f : G → B} (hf : IsStronglyBorel f) : IsStronglyBorel (-f) :=
  isStronglyBorel_iff_stronglyMeasurable_borel.mpr
    (isStronglyBorel_iff_stronglyMeasurable_borel.mp hf).neg

/-- Subtraction preserves `IsWeaklyBorel`. -/
lemma IsWeaklyBorel.sub {f₁ f₂ : G → B} (hf₁ : IsWeaklyBorel f₁) (hf₂ : IsWeaklyBorel f₂) :
    IsWeaklyBorel (f₁ - f₂) :=
  sub_eq_add_neg f₁ f₂ ▸ hf₁.add hf₂.neg

/-- Subtraction preserves `IsStronglyBorel`. -/
lemma IsStronglyBorel.sub {f₁ f₂ : G → B} (hf₁ : IsStronglyBorel f₁) (hf₂ : IsStronglyBorel f₂) :
    IsStronglyBorel (f₁ - f₂) :=
  sub_eq_add_neg f₁ f₂ ▸ hf₁.add hf₂.neg

/-- Scalar multiplication by $c \in \mathbb{R}$ preserves `IsWeaklyBorel`. -/
lemma IsWeaklyBorel.const_smul {f : G → B} (hf : IsWeaklyBorel f) (c : ℝ) :
    IsWeaklyBorel (c • f) := fun φ ↦ by
  let : MeasurableSpace G := borel G
  have h : (fun g ↦ φ ((c • f) g)) = fun g ↦ c * φ (f g) :=
    funext fun g ↦ by simp [map_smul]
  rw [h]
  exact (hf φ).const_mul c

/-- Scalar multiplication by $c \in \mathbb{R}$ preserves `IsStronglyBorel`. -/
lemma IsStronglyBorel.const_smul {f : G → B} (hf : IsStronglyBorel f) (c : ℝ) :
    IsStronglyBorel (c • f) :=
  isStronglyBorel_iff_stronglyMeasurable_borel.mpr
    ((isStronglyBorel_iff_stronglyMeasurable_borel.mp hf).const_smul c)

/-- Postcomposing a weakly Borel map with a continuous linear operator preserves `IsWeaklyBorel`. -/
lemma IsWeaklyBorel.comp_continuousLinearMap {B' : Type*} [NormedAddCommGroup B']
    [NormedSpace ℝ B'] {f : G → B} (hf : IsWeaklyBorel f) (T : B →L[ℝ] B') :
    IsWeaklyBorel (fun g ↦ T (f g)) :=
  fun ψ ↦ hf (ψ.comp T)

/-- Postcomposing a strongly Borel map with a continuous linear operator preserves
`IsStronglyBorel`. -/
lemma IsStronglyBorel.comp_continuousLinearMap {B' : Type*} [NormedAddCommGroup B']
    [NormedSpace ℝ B'] {f : G → B} (hf : IsStronglyBorel f) (T : B →L[ℝ] B') :
    IsStronglyBorel (fun g ↦ T (f g)) :=
  isStronglyBorel_iff_stronglyMeasurable_borel.mpr
    (T.continuous.comp_stronglyMeasurable (isStronglyBorel_iff_stronglyMeasurable_borel.mp hf))

end WeaklyAndStronglyBorel

section ContinuityAndPrecomposition

/-- Every continuous map from a separable topological space into a real normed space is strongly
Borel. -/
theorem _root_.Continuous.isStronglyBorel {G B : Type*} [TopologicalSpace G] [SeparableSpace G]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : G → B} (hf : Continuous f) :
    IsStronglyBorel f :=
  ⟨fun φ ↦ BorelSpace.measurable_eq (α := ℝ) ▸ (φ.continuous.comp hf).borel_measurable,
    isSeparable_range hf⟩

/-- Every continuous map from a separable topological space with measurable open sets into a
pseudometrizable space is strongly measurable, without second-countability assumptions. -/
theorem _root_.Continuous.stronglyMeasurable_of_separableSpace {G B : Type*} [TopologicalSpace G]
    [SeparableSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [TopologicalSpace B]
    [PseudoMetrizableSpace B] {f : G → B} (hf : Continuous f) : StronglyMeasurable f := by
  borelize B
  exact stronglyMeasurable_iff_measurable_separable.mpr ⟨hf.measurable, isSeparable_range hf⟩

/-- Precomposing a weakly Borel map with a Borel measurable map preserves `IsWeaklyBorel`. -/
theorem IsWeaklyBorel.comp_borel {G H B : Type*} [TopologicalSpace G] [TopologicalSpace H]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : G → B} {φ : H → G} (hf : IsWeaklyBorel f)
    (hφ : Measurable[borel H, borel G] φ) : IsWeaklyBorel (f ∘ φ) :=
  fun ψ ↦ @Measurable.comp H G ℝ (borel H) (borel G) _ _ φ (hf ψ) hφ

/-- Precomposing a weakly Borel map with a continuous map preserves `IsWeaklyBorel`. -/
theorem IsWeaklyBorel.comp_continuous {G H B : Type*} [TopologicalSpace G] [TopologicalSpace H]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : G → B} {φ : H → G} (hf : IsWeaklyBorel f)
    (hφ : Continuous φ) : IsWeaklyBorel (f ∘ φ) :=
  hf.comp_borel hφ.borel_measurable

/-- Precomposing a strongly Borel map with a Borel measurable map preserves `IsStronglyBorel`. -/
theorem IsStronglyBorel.comp_borel {G H B : Type*} [TopologicalSpace G] [TopologicalSpace H]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : G → B} {φ : H → G} (hf : IsStronglyBorel f)
    (hφ : Measurable[borel H, borel G] φ) : IsStronglyBorel (f ∘ φ) :=
  isStronglyBorel_iff_stronglyMeasurable_borel.mpr
    (@StronglyMeasurable.comp_measurable G B H _ (borel G) (borel H) f φ
      (isStronglyBorel_iff_stronglyMeasurable_borel.mp hf) hφ)

/-- Precomposing a strongly Borel map with a continuous map preserves `IsStronglyBorel`. -/
theorem IsStronglyBorel.comp_continuous {G H B : Type*} [TopologicalSpace G] [TopologicalSpace H]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : G → B} {φ : H → G} (hf : IsStronglyBorel f)
    (hφ : Continuous φ) : IsStronglyBorel (f ∘ φ) :=
  hf.comp_borel hφ.borel_measurable

end ContinuityAndPrecomposition

section ContractiveGroupRepresentations

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- For a strongly Borel group representation $\pi$, the inverted orbit $g \mapsto \pi(g^{-1})x$ is
strongly Borel on $G$. -/
theorem isStronglyBorel_rep_inv {π : G →* B →L[ℝ] B}
    (hπ_borel : ∀ x, IsStronglyBorel (fun g ↦ π g x)) (x : B) :
    IsStronglyBorel (fun g ↦ π g⁻¹ x) :=
  (hπ_borel x).comp_continuous continuous_inv

/-- For a strongly Borel group representation $\pi$, the two-variable product-inversion orbit
$(g_1, g_2) \mapsto \pi((g_2 g_1)^{-1})x$ is strongly Borel on $G \times G$. -/
theorem isStronglyBorel_rep_mul_inv_prod {π : G →* B →L[ℝ] B}
    (hπ_borel : ∀ x, IsStronglyBorel (fun g ↦ π g x)) (x : B) :
    IsStronglyBorel (fun p : G × G ↦ π (p.2 * p.1)⁻¹ x) :=
  (hπ_borel x).comp_continuous (continuous_snd.mul continuous_fst).inv

section SingleVariableIntegrability

variable [MeasurableSpace G] [OpensMeasurableSpace G] {μ : Measure G}

/-- For a contractive strongly Borel group representation $\pi$ on $B$, $g \mapsto \pi(g^{-1})x$ is
Bochner integrable on every subset $A \subseteq G$ with $\mu(A) < \infty$. -/
theorem integrableOn_rep_inv_of_isStronglyBorel {π : G →* B →L[ℝ] B}
    (hπ_norm : ∀ g, ‖π g‖ ≤ 1) (hπ_borel : ∀ x, IsStronglyBorel (fun g ↦ π g x))
    {A : Set G} (hA : μ A < ∞) (x : B) :
    IntegrableOn (fun g ↦ π g⁻¹ x) A μ := by
  refine (integrableOn_const (C := ‖x‖) (hs := hA.ne)).mono'
    (isStronglyBorel_rep_inv hπ_borel x).aestronglyMeasurable (Eventually.of_forall fun g ↦ ?_)
  simpa only [one_mul] using (π g⁻¹).le_of_opNorm_le (hπ_norm g⁻¹) x

/-- For a contractive strongly Borel group representation $\pi$ on $B$ and a measurable set
$A \subseteq G$ with $\mu(A) < \infty$, the indicator $A.\mathrm{indicator}(g \mapsto \pi(g^{-1})x)$
is Bochner integrable with respect to $\mu$. -/
theorem integrable_indicator_rep_inv_of_isStronglyBorel {π : G →* B →L[ℝ] B}
    (hπ_norm : ∀ g, ‖π g‖ ≤ 1) (hπ_borel : ∀ x, IsStronglyBorel (fun g ↦ π g x))
    {A : Set G} (hA_meas : MeasurableSet A) (hA : μ A < ∞) (x : B) :
    Integrable (A.indicator (fun g ↦ π g⁻¹ x)) μ :=
  (integrable_indicator_iff hA_meas).mpr
    (integrableOn_rep_inv_of_isStronglyBorel hπ_norm hπ_borel hA x)

end SingleVariableIntegrability

section ProductIntegrability

variable [SecondCountableTopology G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {μ : Measure G} [SigmaFinite μ]

/-- On a second-countable topological group $G$ with a $\sigma$-finite measure $\mu$, for any
contractive strongly Borel representation $\pi$ and sets $A, B' \subseteq G$ with $\mu(A) < \infty$
and $\mu(B') < \infty$, $(g_1, g_2) \mapsto \pi((g_2 g_1)^{-1})x$ is Bochner integrable on
$A \times B'$ with respect to $\mu \otimes \mu$. -/
theorem integrableOn_rep_mul_inv_prod_of_isStronglyBorel {π : G →* B →L[ℝ] B}
    (hπ_norm : ∀ g, ‖π g‖ ≤ 1) (hπ_borel : ∀ x, IsStronglyBorel (fun g ↦ π g x))
    {A B' : Set G} (hA : μ A < ∞) (hB' : μ B' < ∞) (x : B) :
    IntegrableOn (fun p : G × G ↦ π (p.2 * p.1)⁻¹ x) (A ×ˢ B') (μ.prod μ) := by
  have hprod : (μ.prod μ) (A ×ˢ B') < ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top hA hB'
  refine (integrableOn_const (C := ‖x‖) (hs := hprod.ne)).mono'
    (isStronglyBorel_rep_mul_inv_prod hπ_borel x).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  simpa only [one_mul] using (π (p.2 * p.1)⁻¹).le_of_opNorm_le (hπ_norm (p.2 * p.1)⁻¹) x

/-- On a second-countable topological group $G$ with a $\sigma$-finite measure $\mu$, for any
contractive strongly Borel representation $\pi$ and measurable sets $A, B' \subseteq G$ with
$\mu(A) < \infty$ and $\mu(B') < \infty$, the product indicator of
$(g_1, g_2) \mapsto \pi((g_2 g_1)^{-1})x$ is Bochner integrable under $\mu \otimes \mu$. -/
theorem integrable_indicator_rep_mul_inv_prod_of_isStronglyBorel {π : G →* B →L[ℝ] B}
    (hπ_norm : ∀ g, ‖π g‖ ≤ 1) (hπ_borel : ∀ x, IsStronglyBorel (fun g ↦ π g x))
    {A B' : Set G} (hA_meas : MeasurableSet A) (hB'_meas : MeasurableSet B')
    (hA : μ A < ∞) (hB' : μ B' < ∞) (x : B) :
    Integrable ((A ×ˢ B').indicator (fun p : G × G ↦ π (p.2 * p.1)⁻¹ x)) (μ.prod μ) :=
  (integrable_indicator_iff (hA_meas.prod hB'_meas)).mpr
    (integrableOn_rep_mul_inv_prod_of_isStronglyBorel hπ_norm hπ_borel hA hB' x)

end ProductIntegrability

end ContractiveGroupRepresentations

section Witnesses

/-- The identity map on $\mathbb{R}$ is strongly Borel. -/
theorem isStronglyBorel_id_real : IsStronglyBorel (id : ℝ → ℝ) :=
  continuous_id.isStronglyBorel

/-- The identity map on $\mathbb{R}$ is weakly Borel. -/
theorem isWeaklyBorel_id_real : IsWeaklyBorel (id : ℝ → ℝ) :=
  isStronglyBorel_id_real.isWeaklyBorel

/-- The unit-vector map `lpSingleReal` from $\mathbb{R}$ into $\ell^\infty(\mathbb{R})$ is not
strongly Borel. -/
theorem not_isStronglyBorel_lpSingleReal : ¬ IsStronglyBorel lpSingleReal :=
  fun h ↦ not_isAESeparablyValued_lpSingleReal_count
    (h.aestronglyMeasurable (μ := Measure.count)).isAESeparablyValued

/-- Unit-vector map $\mathbb{R} \to \ell^2(\mathbb{R})$ sending $x$ to `lp.single 2 x 1`. -/
noncomputable def lpSingleTwoReal (x : ℝ) : lp (fun _ : ℝ ↦ ℝ) 2 := by
  classical exact lp.single 2 x 1

/-- Definitional characterization of `lpSingleTwoReal`. -/
lemma lpSingleTwoReal_def (x : ℝ) :
    lpSingleTwoReal x = by classical exact lp.single 2 x 1 := rfl

@[simp, grind =] lemma lpSingleTwoReal_apply_self (x : ℝ) : lpSingleTwoReal x x = 1 := by
  classical simp [lpSingleTwoReal]

lemma lpSingleTwoReal_apply_of_ne {x y : ℝ} (h : y ≠ x) : lpSingleTwoReal x y = 0 := by
  classical simp [lpSingleTwoReal, h]

private lemma measurable_of_countable_support_real {g : ℝ → ℝ}
    (hsupp : (Function.support g).Countable) : Measurable g := by
  intro S _
  by_cases h0 : (0 : ℝ) ∈ S
  · rw [← compl_compl (g ⁻¹' S), MeasurableSet.compl_iff, ← preimage_compl]
    have hsub : g ⁻¹' Sᶜ ⊆ Function.support g := fun x (hx : g x ∉ S) hg0 ↦ hx (hg0 ▸ h0)
    exact (hsupp.mono hsub).measurableSet
  · have hsub : g ⁻¹' S ⊆ Function.support g := fun x (hx : g x ∈ S) hg0 ↦ h0 (hg0 ▸ hx)
    exact (hsupp.mono hsub).measurableSet

/-- The unit-vector map `lpSingleTwoReal` into $\ell^2(\mathbb{R})$ is weakly Borel: every
functional $\varphi \in \ell^2(\mathbb{R})^*$ is nonzero on at most countably many standard unit
vectors, making $x \mapsto \varphi(e_{2,x})$ Borel measurable. -/
theorem isWeaklyBorel_lpSingleTwoReal : IsWeaklyBorel lpSingleTwoReal := by
  rw [isWeaklyBorel_iff, ← BorelSpace.measurable_eq (α := ℝ)]
  intro φ
  refine measurable_of_countable_support_real ?_
  have hcov : Function.support (fun x ↦ φ (lpSingleTwoReal x)) ⊆
      ⋃ n : ℕ, {x : ℝ | 1 / ((n : ℝ) + 1) ≤ |φ (lpSingleTwoReal x)|} := by
    intro x hx
    rw [Function.mem_support, ← abs_pos] at hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
    exact mem_iUnion.mpr ⟨n, hn.le⟩
  refine Set.Countable.mono hcov (countable_iUnion fun n ↦ ?_)
  refine Set.Finite.countable ?_
  by_contra hinf
  have hinf' : {x : ℝ | 1 / ((n : ℝ) + 1) ≤ |φ (lpSingleTwoReal x)|}.Infinite := hinf
  let K : ℕ := Nat.ceil ((‖φ‖ * ((n : ℝ) + 1)) ^ 2) + 1
  obtain ⟨s, hs, hcard⟩ := hinf'.exists_subset_card_eq K
  let c : ℝ → ℝ := fun x ↦ if 0 ≤ φ (lpSingleTwoReal x) then 1 else -1
  let u : lp (fun _ : ℝ ↦ ℝ) 2 := ∑ x ∈ s, c x • lpSingleTwoReal x
  have hu_eq : u = by classical exact ∑ x ∈ s, lp.single 2 x (c x) := by
    classical
    refine lp.ext (funext fun y ↦ ?_)
    simp only [u, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lpSingleTwoReal, lp.coeFn_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
  have hnorm_sq : ‖u‖ ^ 2 = (s.card : ℝ) := by
    classical
    have hrpow := lp.norm_sum_single (p := 2) (E := fun _ : ℝ ↦ ℝ)
      (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) c s
    have htoReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [← hu_eq, htoReal, Real.rpow_two] at hrpow
    refine hrpow.trans ?_
    have hc_one : ∀ x ∈ s, ‖c x‖ ^ (2 : ℝ) = 1 := fun x _ ↦ by
      rw [Real.rpow_two]
      simp only [c]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hc_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hφ_u : (s.card : ℝ) / ((n : ℝ) + 1) ≤ φ u := by
    have hsum : φ u = ∑ x ∈ s, |φ (lpSingleTwoReal x)| := by
      simp only [u, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [c]
      split_ifs with hnonneg
      · rw [one_mul, abs_of_nonneg hnonneg]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hnonneg)]
    rw [hsum, div_eq_mul_one_div, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x hx ↦ hs hx
  have hφ_upper : φ u ≤ ‖φ‖ * ‖u‖ :=
    (le_abs_self (φ u)).trans ((Real.norm_eq_abs _).symm.trans_le (φ.le_opNorm u))
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcard_le_prod : (s.card : ℝ) ≤ (‖φ‖ * ((n : ℝ) + 1)) * ‖u‖ := by
    have hdiv := hφ_u.trans hφ_upper
    exact (div_le_iff₀ hn_pos).mp hdiv |>.trans_eq (by ring)
  have hsq : (s.card : ℝ) ^ 2 ≤ (‖φ‖ * ((n : ℝ) + 1)) ^ 2 * (s.card : ℝ) := by
    have hmul := mul_self_le_mul_self (Nat.cast_nonneg s.card) hcard_le_prod
    calc
      (s.card : ℝ) ^ 2 = (s.card : ℝ) * (s.card : ℝ) := sq _
      _ ≤ ((‖φ‖ * ((n : ℝ) + 1)) * ‖u‖) * ((‖φ‖ * ((n : ℝ) + 1)) * ‖u‖) := hmul
      _ = (‖φ‖ * ((n : ℝ) + 1)) ^ 2 * ‖u‖ ^ 2 := by ring
      _ = (‖φ‖ * ((n : ℝ) + 1)) ^ 2 * (s.card : ℝ) := by rw [hnorm_sq]
  have hK_pos : (0 : ℝ) < (s.card : ℝ) := by
    rw [hcard]
    exact Nat.cast_pos.mpr (Nat.succ_pos _)
  have hcard_le : (s.card : ℝ) ≤ (‖φ‖ * ((n : ℝ) + 1)) ^ 2 :=
    le_of_mul_le_mul_right (by simpa only [sq] using hsq) hK_pos
  have hceil : (‖φ‖ * ((n : ℝ) + 1)) ^ 2 ≤ (Nat.ceil ((‖φ‖ * ((n : ℝ) + 1)) ^ 2) : ℝ) :=
    Nat.le_ceil _
  have hcard_cast : (s.card : ℝ) = (Nat.ceil ((‖φ‖ * ((n : ℝ) + 1)) ^ 2) : ℝ) + 1 := by
    rw [hcard]
    dsimp only [K]
    push_cast
    rfl
  linarith

/-- The unit-vector map `lpSingleTwoReal` into $\ell^2(\mathbb{R})$ is not strongly Borel because
its range is uncountable and discrete at distance $\ge 1$. -/
theorem not_isStronglyBorel_lpSingleTwoReal : ¬ IsStronglyBorel lpSingleTwoReal := by
  rintro ⟨_, ⟨D, hD_cnt, hD_clos⟩⟩
  choose g hg using fun x : ℝ ↦
    let ⟨d, hdD, hdist⟩ :=
      Metric.mem_closure_iff.mp (hD_clos (mem_range_self x)) (1 / 2) (by norm_num)
    (⟨⟨d, hdD⟩, hdist⟩ : ∃ d : D, dist (lpSingleTwoReal x) d.1 < 1 / 2)
  have hg_inj : Function.Injective g := fun x y hxy ↦ by
    by_contra hne
    have h1 : (1 : ℝ) ≤ ‖lpSingleTwoReal x - lpSingleTwoReal y‖ := by
      simpa [lpSingleTwoReal_apply_self, lpSingleTwoReal_apply_of_ne hne] using
        lp.norm_apply_le_norm (p := 2) (by norm_num) (lpSingleTwoReal x - lpSingleTwoReal y) x
    have hx := hg x
    rw [hxy] at hx
    have hlt : dist (lpSingleTwoReal x) (lpSingleTwoReal y) < 1 :=
      (dist_triangle_right _ _ (g y).1).trans_lt (by linarith [hx, hg y])
    linarith [dist_eq_norm (lpSingleTwoReal x) (lpSingleTwoReal y)]
  have : Countable D := hD_cnt.to_subtype
  have : Countable ℝ := hg_inj.countable
  have hvol : (volume : Measure ℝ) Set.univ = 0 := Set.Countable.measure_zero (Set.to_countable _) _
  simp at hvol

/-- Strict separation between `IsWeaklyBorel` and `IsStronglyBorel`: there exists a map from
$\mathbb{R}$ into $\ell^2(\mathbb{R})$ that is weakly Borel yet not strongly Borel. -/
theorem exists_isWeaklyBorel_and_not_isStronglyBorel :
    ∃ f : ℝ → lp (fun _ : ℝ ↦ ℝ) 2, IsWeaklyBorel f ∧ ¬ IsStronglyBorel f :=
  ⟨lpSingleTwoReal, isWeaklyBorel_lpSingleTwoReal, not_isStronglyBorel_lpSingleTwoReal⟩

/-- Equipping the domain $\mathbb{R}$ with the indiscrete topology `⊤`, the identity map into
$(\mathbb{R}, \lVert \cdot \rVert)$ fails to be weakly Borel. -/
theorem not_isWeaklyBorel_id_top : ¬ @IsWeaklyBorel ℝ ℝ ⊤ _ _ id := by
  have hborel : @borel ℝ ⊤ = ⊥ :=
    le_bot_iff.mp <| MeasurableSpace.generateFrom_le fun s hs ↦ by
      rcases (TopologicalSpace.isOpen_top_iff s).mp hs with rfl | rfl <;> simp
  intro h
  have hw := (@isWeaklyBorel_iff_isWeaklyMeasurable_borel ℝ ℝ ⊤ _ _ id).mp h
  rw [hborel] at hw
  exact not_isWeaklyMeasurable_id_bot hw

private def ratDiffSetoid : Setoid ℝ where
  r x y := ∃ q : ℚ, x - y = q
  iseqv :=
    ⟨fun x ↦ ⟨0, by simp⟩,
      fun ⟨q, hq⟩ ↦ ⟨-q, by push_cast; linarith⟩,
      fun ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦ ⟨q₁ + q₂, by push_cast; linarith⟩⟩

/-- Even for the standard Euclidean topology on $\mathbb{R}$, there exists a function
$f : \mathbb{R} \to \mathbb{R}$ that fails to be weakly Borel (constructed as the indicator of a
Vitali selector in $(0, 1)$). -/
theorem exists_not_isWeaklyBorel_real : ∃ f : ℝ → ℝ, ¬ IsWeaklyBorel f := by
  have hex : ∀ c : Quotient ratDiffSetoid,
      ∃ y : ℝ, y ∈ Set.Ioo (0 : ℝ) 1 ∧ Quotient.mk ratDiffSetoid y = c := by
    intro c
    let x := Quotient.out c
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - 1 < x by linarith)
    refine ⟨x - (q : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
    exact (Quotient.sound (s := ratDiffSetoid) ⟨-q, by push_cast; ring⟩).trans (Quotient.out_eq c)
  choose rep hrep_mem hrep_mk using hex
  let V : Set ℝ := Set.range rep
  have hnot_meas : ¬ MeasurableSet V := by
    intro hV
    let Q₁ := {q : ℚ // -1 < (q : ℝ) ∧ (q : ℝ) < 1}
    let T : Q₁ → Set ℝ := fun q ↦ (fun y : ℝ ↦ y + (-(q.1 : ℝ))) ⁻¹' V
    have hT_meas : ∀ q : Q₁, MeasurableSet (T q) := fun q ↦
      hV.preimage (measurable_id.add measurable_const)
    have hT_vol : ∀ q : Q₁, (volume : Measure ℝ) (T q) = (volume : Measure ℝ) V := fun q ↦
      measure_preimage_add_right (volume : Measure ℝ) (-(q.1 : ℝ)) V
    have hT_disj : Pairwise (Function.onFun Disjoint T) := by
      intro q₁ q₂ hne
      change Disjoint (T q₁) (T q₂)
      rw [Set.disjoint_left]
      rintro y ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
      have hdiff : rep c₁ - rep c₂ = ((q₂.1 - q₁.1 : ℚ) : ℝ) := by
        push_cast
        linarith
      have hc_eq : c₁ = c₂ := by
        rw [← hrep_mk c₁, ← hrep_mk c₂]
        exact Quotient.sound (s := ratDiffSetoid) ⟨q₂.1 - q₁.1, hdiff⟩
      subst hc_eq
      have hq_eq : (q₁.1 : ℝ) = (q₂.1 : ℝ) := by linarith
      exact hne (Subtype.ext (Rat.cast_injective hq_eq))
    have hcov : Set.Ioo (0 : ℝ) 1 ⊆ ⋃ q : Q₁, T q := by
      intro y hy
      let c := Quotient.mk ratDiffSetoid y
      have hmk : Quotient.mk ratDiffSetoid y = Quotient.mk ratDiffSetoid (rep c) :=
        (hrep_mk c).symm
      obtain ⟨q, hq⟩ := Quotient.exact hmk
      have hrep_y := hrep_mem c
      have hq_bounds : -1 < (q : ℝ) ∧ (q : ℝ) < 1 := ⟨by linarith [hy.1, hrep_y.2],
        by linarith [hy.2, hrep_y.1]⟩
      refine mem_iUnion.mpr ⟨⟨q, hq_bounds⟩, ?_⟩
      exact ⟨c, by linarith⟩
    have hsub : (⋃ q : Q₁, T q) ⊆ Set.Ioo (-1 : ℝ) 2 := by
      rintro y hy
      rcases mem_iUnion.mp hy with ⟨q, c, hc⟩
      have hrep_c := hrep_mem c
      exact ⟨by linarith [q.2.1, hrep_c.1], by linarith [q.2.2, hrep_c.2]⟩
    have htsum_eq : (volume : Measure ℝ) (⋃ q : Q₁, T q) = ∑' _ : Q₁, (volume : Measure ℝ) V := by
      rw [measure_iUnion hT_disj hT_meas]
      exact tsum_congr hT_vol
    have hlow : (1 : ℝ≥0∞) ≤ ∑' _ : Q₁, (volume : Measure ℝ) V := by
      calc
        (1 : ℝ≥0∞) = (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) := by simp [Real.volume_Ioo]
        _ ≤ (volume : Measure ℝ) (⋃ q : Q₁, T q) := measure_mono hcov
        _ = ∑' _ : Q₁, (volume : Measure ℝ) V := htsum_eq
    have hup : (∑' _ : Q₁, (volume : Measure ℝ) V) < ∞ := by
      calc
        (∑' _ : Q₁, (volume : Measure ℝ) V) = (volume : Measure ℝ) (⋃ q : Q₁, T q) :=
            htsum_eq.symm
        _ ≤ (volume : Measure ℝ) (Set.Ioo (-1 : ℝ) 2) := measure_mono hsub
        _ = ENNReal.ofReal 3 := by norm_num [Real.volume_Ioo]
        _ < ∞ := ENNReal.ofReal_lt_top
    have hV_ne : (volume : Measure ℝ) V ≠ 0 := fun h0 ↦ by simp [h0] at hlow
    let emb : ℕ → Q₁ := fun n ↦
      ⟨1 / ((n : ℚ) + 2), by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        push_cast
        exact ⟨by linarith [div_pos zero_lt_one hpos], (div_lt_one hpos).mpr hgt1⟩⟩
    have hemb_inj : Function.Injective emb := fun m n hmn ↦ by
      have h1 : (1 : ℚ) / ((m : ℚ) + 2) = 1 / ((n : ℚ) + 2) := congr_arg Subtype.val hmn
      simp only [one_div, inv_inj] at h1
      exact Nat.cast_injective (add_right_cancel h1)
    have : Infinite Q₁ := Infinite.of_injective emb hemb_inj
    exact hup.ne (ENNReal.tsum_const_eq_top_of_ne_zero hV_ne)
  refine ⟨V.indicator (fun _ : ℝ ↦ (1 : ℝ)), fun hwb ↦ hnot_meas ?_⟩
  have hmeas : Measurable (V.indicator (fun _ : ℝ ↦ (1 : ℝ))) :=
    BorelSpace.measurable_eq (α := ℝ) ▸ (isWeaklyBorel_iff.mp hwb) (ContinuousLinearMap.id ℝ ℝ)
  have hpre : V.indicator (fun _ : ℝ ↦ (1 : ℝ)) ⁻¹' Set.Ioi (0 : ℝ) = V := by
    ext x
    by_cases hx : x ∈ V <;> simp [hx]
  exact hpre ▸ hmeas measurableSet_Ioi

end Witnesses

end MeasureTheory

