module

public import PaperLib.AlgebraicGeometry.Arakelov.Divisor.Principal
public import TauCeti.NumberTheory.NumberField.Units.Log.Hyperplane

/-!
# Topology on Arakelov Divisors, Linear Equivalence, and Principal Subgroup

Let $K$ be a number field with ring of integers $\mathcal{O}_K$, trace-zero logarithmic hyperplane
$H_K \subseteq \mathbb{R}^{\Sigma_\infty(K)}$ (`TauCeti.singleParityCheckCode ℝ (InfinitePlace K)`),
and full logarithmic unit lattice $\Lambda_K \subseteq H_K$ (`TauCeti.fullUnitLattice K`).

This module introduces the weighted negative logarithmic unit homomorphism
$\ell_K : \mathcal{O}_K^\times \to H_K$ with kernel $\mu(K)$ and image $\Lambda_K$, defines the
principal divisor subgroup $\widehat{\mathrm{P}}(K) \subseteq \mathrm{Div}_{\mathrm{Ar}}(K)$ and
linear equivalence of Arakelov divisors (with equivalence-relation laws and separating witnesses
over $\mathbb{Q}$), equips `NumberField.ArakelovDivisor K` with its canonical product topology
(discrete on finite Weil divisors, Euclidean on archimedean weights), proves continuity of
`finPart`, `infPart`, `ofInfinite`, and `degree`, and establishes closedness of both
$\ker(\widehat{\deg})$ and $\widehat{\mathrm{P}}(K)$.

## Main declarations

- `NumberField.negUnitLogHom`, `NumberField.ker_negUnitLogHom`, `NumberField.range_negUnitLogHom`,
  `NumberField.exact_torsion_negUnitLogHom`: the weighted negative logarithmic unit homomorphism
  $\ell_K : \mathcal{O}_K^\times \to H_K$ with kernel $\mu(K)$ and image $\Lambda_K$.
- `NumberField.ArakelovDivisor.principalSubgroup`,
  `NumberField.ArakelovDivisor.LinearlyEquivalent`,
  `NumberField.ArakelovDivisor.linearlyEquivalent_zero_principalDivisor_two_rat`,
  `NumberField.ArakelovDivisor.not_linearlyEquivalent_zero_ofInfinite_one_rat`: subgroup
  $\widehat{\mathrm{P}}(K)$ of principal Arakelov divisors, linear equivalence, and separating
  witnesses over $\mathbb{Q}$.
- `NumberField.ArakelovDivisor.instTopologicalSpace`,
  `NumberField.ArakelovDivisor.instIsTopologicalAddGroup`,
  `NumberField.ArakelovDivisor.continuous_degree`,
  `NumberField.ArakelovDivisor.isClosed_ker_degree`,
  `NumberField.ArakelovDivisor.isClosed_principalSubgroup`: canonical topological abelian group
  structure on `ArakelovDivisor K`, continuity of Arakelov degree, and closedness of the
  principal divisor subgroup.
-/

@[expose] public section

open IsDedekindDomain NumberField Topology
open scoped nonZeroDivisors

namespace NumberField

private lemma exists_ringOfIntegers_unit_of_toPrincipalIdeal_eq_one
    {K : Type*} [Field K] [NumberField K] {f : Kˣ}
    (h : toPrincipalIdeal (𝓞 K) K f = 1) :
    ∃ u : (𝓞 K)ˣ, (u : K) = (f : K) := by
  have hval : (toPrincipalIdeal (𝓞 K) K f : FractionalIdeal (𝓞 K)⁰ K) = 1 :=
    congrArg Units.val h
  have hmem1 : (f : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [← hval, coe_toPrincipalIdeal]; exact FractionalIdeal.mem_spanSingleton_self _ _
  have hmem2 : ((f⁻¹ : Kˣ) : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    have hval' : (toPrincipalIdeal (𝓞 K) K f⁻¹ : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
      rw [map_inv, h, inv_one, Units.val_one]
    rw [← hval', coe_toPrincipalIdeal]; exact FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hmem1
  obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hmem2
  have hab : a * b = 1 := IsFractionRing.injective (𝓞 K) K
    (by rw [map_mul, map_one, ha, hb, Units.mul_inv])
  exact ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, ha⟩

private lemma toPrincipalIdeal_coe_ringOfIntegers_unit
    {K : Type*} [Field K] [NumberField K] (u : (𝓞 K)ˣ) :
    toPrincipalIdeal (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) = 1 := by
  apply Units.ext
  rw [coe_toPrincipalIdeal, Units.val_one]
  refine le_antisymm
    (FractionalIdeal.spanSingleton_le_iff_mem.mpr
      ((FractionalIdeal.mem_one_iff (𝓞 K)⁰).mpr ⟨u, rfl⟩)) fun x hx ↦ ?_
  obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hx
  refine (FractionalIdeal.mem_spanSingleton (𝓞 K)⁰).mpr ⟨r * ↑u⁻¹, ?_⟩
  rw [Algebra.smul_def, map_mul, mul_assoc]
  change algebraMap (𝓞 K) K r * (algebraMap (𝓞 K) K ↑u⁻¹ * algebraMap (𝓞 K) K ↑u) = _
  rw [← map_mul, Units.inv_mul, map_one, mul_one]

section NegUnitLog

variable (K : Type*) [Field K] [NumberField K]

/-- The weighted negative logarithmic unit homomorphism
$\ell_K : \mathrm{Additive}(\mathcal{O}_K^\times) \to H_K$ into the trace-zero hyperplane
`TauCeti.singleParityCheckCode ℝ (InfinitePlace K)`, sending a unit $u \in \mathcal{O}_K^\times$ to
$w \mapsto -n_w \log \lvert u \rvert_w$. -/
noncomputable def negUnitLogHom :
    Additive (𝓞 K)ˣ →+ TauCeti.singleParityCheckCode ℝ (InfinitePlace K) :=
  -(TauCeti.unitLogEmbedding K)

/-- Definitional identity `negUnitLogHom K = -(TauCeti.unitLogEmbedding K)`. -/
lemma negUnitLogHom_def : negUnitLogHom K = -(TauCeti.unitLogEmbedding K) := rfl

/-- Coordinate formula `(negUnitLogHom K u).val w = -(w.mult : ℝ) * Real.log (w u)`. -/
@[simp, grind =]
lemma negUnitLogHom_apply_val (u : Additive (𝓞 K)ˣ) (w : InfinitePlace K) :
    (negUnitLogHom K u).val w = -(w.mult : ℝ) * Real.log (w (u.toMul : K)) := by
  simp [negUnitLogHom]

/-- The kernel of $\ell_K$ is the torsion subgroup $\mu(K) \subseteq \mathcal{O}_K^\times$ of roots
of unity. -/
theorem ker_negUnitLogHom :
    (negUnitLogHom K).ker = (NumberField.Units.torsion K).toAddSubgroup := by
  ext u; simp [negUnitLogHom, ← TauCeti.unitLogEmbedding_ker]

/-- The image $\Lambda_K = \mathrm{im}(\ell_K)$ coincides with the full logarithmic unit lattice
`TauCeti.fullUnitLattice K` in $H_K$. -/
theorem range_negUnitLogHom :
    (negUnitLogHom K).range = (TauCeti.fullUnitLattice K).toAddSubgroup := by
  ext v
  simp only [negUnitLogHom, AddMonoidHom.mem_range, AddMonoidHom.neg_apply,
    Submodule.mem_toAddSubgroup, TauCeti.mem_fullUnitLattice]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨-u, by rw [map_neg, hu]⟩,
    fun ⟨u, hu⟩ ↦ ⟨-u, by rw [map_neg, neg_neg, hu]⟩⟩

/-- Exactness at $\mathcal{O}_K^\times$ of
$1 \to \mu(K) \to \mathcal{O}_K^\times \xrightarrow{\ell_K} H_K$. -/
theorem exact_torsion_negUnitLogHom :
    Function.Exact (NumberField.Units.torsion K).toAddSubgroup.subtype (negUnitLogHom K) := by
  rw [AddMonoidHom.exact_iff, ker_negUnitLogHom, AddSubgroup.range_subtype]

end NegUnitLog

namespace ArakelovDivisor

section PrincipalSubgroupDef

variable (K : Type*) [Field K] [NumberField K]

/-- The additive subgroup $\widehat{\mathrm{P}}(K) := \mathrm{im}(\widehat{\mathrm{div}})$ of
principal Arakelov divisors in `ArakelovDivisor K`. -/
noncomputable def principalSubgroup : AddSubgroup (ArakelovDivisor K) :=
  (principalDivisorAddHom (K := K)).range

/-- Definitional identity `principalSubgroup K = (principalDivisorAddHom (K := K)).range`. -/
lemma principalSubgroup_def : principalSubgroup K = (principalDivisorAddHom (K := K)).range := rfl

end PrincipalSubgroupDef

section PrincipalAndLinearEquiv

variable {K : Type*} [Field K] [NumberField K]

/-- An Arakelov divisor lies in `principalSubgroup K` iff it equals `principalDivisor f` for some
$f \in K^\times$. -/
@[simp, grind =]
lemma mem_principalSubgroup {D : ArakelovDivisor K} :
    D ∈ principalSubgroup K ↔ ∃ f : Kˣ, principalDivisor f = D := by
  simp only [principalSubgroup, AddMonoidHom.mem_range, principalDivisorAddHom_apply]
  exact Additive.toMul.exists_congr_left

/-- Every principal Arakelov divisor `principalDivisor f` lies in `principalSubgroup K`. -/
lemma principalDivisor_mem_principalSubgroup (f : Kˣ) :
    principalDivisor f ∈ principalSubgroup K :=
  mem_principalSubgroup.mpr ⟨f, rfl⟩

/-- Two Arakelov divisors $D$ and $E$ are *linearly equivalent* if $D - E \in
\widehat{\mathrm{P}}(K)$. -/
def LinearlyEquivalent (D E : ArakelovDivisor K) : Prop :=
  D - E ∈ principalSubgroup K

/-- Definitional equality `D.LinearlyEquivalent E = (D - E ∈ principalSubgroup K)`. -/
lemma linearlyEquivalent_def (D E : ArakelovDivisor K) :
    D.LinearlyEquivalent E = (D - E ∈ principalSubgroup K) := rfl

/-- Two Arakelov divisors `D` and `E` are linearly equivalent iff `D - E` is principal. -/
@[simp, grind =]
lemma linearlyEquivalent_iff {D E : ArakelovDivisor K} :
    D.LinearlyEquivalent E ↔ ∃ f : Kˣ, principalDivisor f = D - E := by
  rw [LinearlyEquivalent, mem_principalSubgroup]

/-- Reflexivity of linear equivalence on Arakelov divisors. -/
@[refl]
theorem LinearlyEquivalent.refl (D : ArakelovDivisor K) : D.LinearlyEquivalent D := by
  rw [LinearlyEquivalent, sub_self]; exact (principalSubgroup K).zero_mem

/-- Symmetry of linear equivalence on Arakelov divisors. -/
@[symm]
theorem LinearlyEquivalent.symm {D E : ArakelovDivisor K} (h : D.LinearlyEquivalent E) :
    E.LinearlyEquivalent D := by
  rw [LinearlyEquivalent, ← neg_sub]; exact (principalSubgroup K).neg_mem h

/-- Transitivity of linear equivalence on Arakelov divisors. -/
@[trans]
theorem LinearlyEquivalent.trans {D E F : ArakelovDivisor K}
    (hDE : D.LinearlyEquivalent E) (hEF : E.LinearlyEquivalent F) :
    D.LinearlyEquivalent F := by
  rw [LinearlyEquivalent, show D - F = (D - E) + (E - F) by abel]
  exact (principalSubgroup K).add_mem hDE hEF

/-- Linearly equivalent Arakelov divisors have equal Arakelov degree. -/
theorem LinearlyEquivalent.degree_eq {D E : ArakelovDivisor K} (h : D.LinearlyEquivalent E) :
    D.degree = E.degree := by
  obtain ⟨f, hf⟩ := linearlyEquivalent_iff.mp h
  have hdeg := congrArg degree hf
  rw [degree_principalDivisor, map_sub] at hdeg
  linarith

end PrincipalAndLinearEquiv

section LinearEquivWitnesses

/-- Over $\mathbb{Q}$, the zero divisor and $\widehat{\mathrm{div}}(2)$ are linearly equivalent. -/
theorem linearlyEquivalent_zero_principalDivisor_two_rat :
    (0 : ArakelovDivisor ℚ).LinearlyEquivalent
      (principalDivisor (Units.mk0 (2 : ℚ) (by norm_num))) := by
  rw [linearlyEquivalent_iff]
  exact ⟨(Units.mk0 (2 : ℚ) (by norm_num))⁻¹, by rw [principalDivisor_inv, zero_sub]⟩

/-- Over $\mathbb{Q}$, the zero divisor and the constant archimedean divisor $(0, w \mapsto 1)$ are
not linearly equivalent because their Arakelov degrees differ. -/
theorem not_linearlyEquivalent_zero_ofInfinite_one_rat :
    ¬ (0 : ArakelovDivisor ℚ).LinearlyEquivalent
      (ofInfinite fun _ : InfinitePlace ℚ ↦ (1 : ℝ)) := by
  intro h
  have hdeg := h.degree_eq
  have hpos : 0 < (ofInfinite fun _ : InfinitePlace ℚ ↦ (1 : ℝ)).degree := by
    rw [degree_ofInfinite]
    simp only [mul_one, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, Nat.cast_pos]
    exact Module.finrank_pos
  rw [map_zero] at hdeg
  linarith

end LinearEquivWitnesses

section Topology

variable {K : Type*} [Field K] [NumberField K]

/-- The canonical topology on `ArakelovDivisor K`, induced along `ArakelovDivisor.equivProd` from
the product of the discrete topology on `HeightOneSpectrum (𝓞 K) →₀ ℤ` and the Euclidean product
topology on `InfinitePlace K → ℝ`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (ArakelovDivisor K) :=
  @TopologicalSpace.induced _ _ (equivProd (K := K))
    (@instTopologicalSpaceProd (HeightOneSpectrum (𝓞 K) →₀ ℤ) (InfinitePlace K → ℝ) ⊥
      inferInstance)

/-- `ArakelovDivisor K` is a topological abelian group with respect to its canonical product
topology. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (ArakelovDivisor K) := by
  let _ : TopologicalSpace (HeightOneSpectrum (𝓞 K) →₀ ℤ) := ⊥
  have : DiscreteTopology (HeightOneSpectrum (𝓞 K) →₀ ℤ) := ⟨rfl⟩
  have : IsTopologicalAddGroup (HeightOneSpectrum (𝓞 K) →₀ ℤ) := inferInstance
  exact Topology.IsInducing.isTopologicalAddGroup (equivProd (K := K)).toAddMonoidHom ⟨rfl⟩

/-- Continuity of the finite Weil-divisor projection `finPart` into the discrete topology on
`HeightOneSpectrum (𝓞 K) →₀ ℤ`. -/
theorem continuous_finPart_discrete :
    @Continuous (ArakelovDivisor K) (HeightOneSpectrum (𝓞 K) →₀ ℤ) inferInstance ⊥
      ArakelovDivisor.finPart := by
  let _ : TopologicalSpace (HeightOneSpectrum (𝓞 K) →₀ ℤ) := ⊥
  exact continuous_fst.comp (continuous_induced_dom (f := equivProd (K := K)))

/-- Continuity of the archimedean projection `infPart` on `ArakelovDivisor K`. -/
theorem continuous_infPart : Continuous (ArakelovDivisor.infPart (K := K)) := by
  let _ : TopologicalSpace (HeightOneSpectrum (𝓞 K) →₀ ℤ) := ⊥
  exact continuous_snd.comp (continuous_induced_dom (f := equivProd (K := K)))

/-- Continuity of the archimedean inclusion `ofInfinite` into `ArakelovDivisor K`. -/
theorem continuous_ofInfinite : Continuous (ofInfinite (K := K)) := by
  let _ : TopologicalSpace (HeightOneSpectrum (𝓞 K) →₀ ℤ) := ⊥
  rw [continuous_induced_rng]
  exact continuous_const.prodMk continuous_id

/-- Continuity of the Arakelov degree homomorphism $\widehat{\deg} : \mathrm{Div}_{\mathrm{Ar}}(K)
\to \mathbb{R}$. -/
theorem continuous_degree : Continuous (degree (K := K)) := by
  let _ : TopologicalSpace (HeightOneSpectrum (𝓞 K) →₀ ℤ) := ⊥
  have : DiscreteTopology (HeightOneSpectrum (𝓞 K) →₀ ℤ) := ⟨rfl⟩
  have hfin : Continuous (fun D : ArakelovDivisor K ↦
      D.finPart.sum fun p n ↦ (n : ℝ) * Real.log (Ideal.absNorm p.asIdeal : ℝ)) :=
    (continuous_of_discreteTopology (f := fun D_fin : HeightOneSpectrum (𝓞 K) →₀ ℤ ↦
      D_fin.sum fun p n ↦ (n : ℝ) * Real.log (Ideal.absNorm p.asIdeal : ℝ))).comp
      continuous_finPart_discrete
  have hinf_map : Continuous (fun g : InfinitePlace K → ℝ ↦
      ∑ w : InfinitePlace K, (w.mult : ℝ) * g w) := by fun_prop
  have hinf : Continuous (fun D : ArakelovDivisor K ↦
      ∑ w : InfinitePlace K, (w.mult : ℝ) * D.infPart w) :=
    hinf_map.comp continuous_infPart
  rw [show (degree (K := K) : ArakelovDivisor K → ℝ) = _ from funext degree_apply]
  exact hfin.add hinf

/-- The degree-zero divisor subgroup $\ker(\widehat{\deg}) \subseteq \mathrm{Div}_{\mathrm{Ar}}(K)$
is closed. -/
theorem isClosed_ker_degree : IsClosed (degree (K := K)).ker.carrier :=
  isClosed_singleton.preimage continuous_degree

/-- The subgroup $\widehat{\mathrm{P}}(K)$ of principal Arakelov divisors is closed in
`ArakelovDivisor K` because each discrete finite-divisor fiber is either empty or an affine
translate of the rescaled discrete unit lattice $\Lambda_K$. -/
theorem isClosed_principalSubgroup :
    IsClosed (principalSubgroup K : Set (ArakelovDivisor K)) := by
  let _ : TopologicalSpace (HeightOneSpectrum (𝓞 K) →₀ ℤ) := ⊥
  have : DiscreteTopology (HeightOneSpectrum (𝓞 K) →₀ ℤ) := ⟨rfl⟩
  have : DiscreteTopology (TauCeti.fullUnitLattice K).toAddSubgroup :=
    TauCeti.discreteTopology_fullUnitLattice K
  have hLatClosed : IsClosed ((TauCeti.fullUnitLattice K).toAddSubgroup :
      Set (TauCeti.singleParityCheckCode ℝ (InfinitePlace K))) :=
    (TauCeti.fullUnitLattice K).toAddSubgroup.isClosed_of_discreteTopology
  have hHypClosed : IsClosed (TauCeti.singleParityCheckCode ℝ (InfinitePlace K) :
      Set (InfinitePlace K → ℝ)) := by
    have hsum : Continuous (fun g : InfinitePlace K → ℝ ↦ ∑ w, g w) := by fun_prop
    rw [show (TauCeti.singleParityCheckCode ℝ (InfinitePlace K) : Set (InfinitePlace K → ℝ)) =
        (fun g : InfinitePlace K → ℝ ↦ ∑ w, g w) ⁻¹' {(0 : ℝ)} by ext g; simp]
    exact isClosed_singleton.preimage hsum
  have hValImg : IsClosed (Subtype.val '' ((TauCeti.fullUnitLattice K).toAddSubgroup :
      Set (TauCeti.singleParityCheckCode ℝ (InfinitePlace K)))) :=
    hHypClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hLatClosed
  let scaleEquiv : (InfinitePlace K → ℝ) ≃ₜ (InfinitePlace K → ℝ) :=
    Homeomorph.piCongrRight fun w ↦ Homeomorph.mulLeft₀ (1 / (w.mult : ℝ))
      (one_div_ne_zero InfinitePlace.mult_coe_ne_zero)
  have hUnitSliceClosed : IsClosed (scaleEquiv '' (Subtype.val ''
      ((TauCeti.fullUnitLattice K).toAddSubgroup :
        Set (TauCeti.singleParityCheckCode ℝ (InfinitePlace K))))) :=
    scaleEquiv.isClosed_image.mpr hValImg
  rw [isClosed_induced_iff]
  refine ⟨equivProd '' (principalSubgroup K : Set (ArakelovDivisor K)), ?_,
    (equivProd (K := K)).toEquiv.preimage_image _⟩
  rw [← isOpen_compl_iff, isOpen_prod_iff]
  rintro d y hdy
  by_cases hex : ∃ f₀ : Kˣ, (principalDivisor f₀).finPart = d
  · obtain ⟨f₀, hf₀⟩ := hex
    let S : Set (InfinitePlace K → ℝ) :=
      (Homeomorph.addLeft (principalDivisor f₀).infPart) ''
        (scaleEquiv '' (Subtype.val '' ((TauCeti.fullUnitLattice K).toAddSubgroup :
          Set (TauCeti.singleParityCheckCode ℝ (InfinitePlace K)))))
    have hS_closed : IsClosed S := (Homeomorph.addLeft _).isClosed_image.mpr hUnitSliceClosed
    have hslice : ∀ z : InfinitePlace K → ℝ,
        (d, z) ∈ equivProd '' (principalSubgroup K : Set (ArakelovDivisor K)) ↔ z ∈ S := fun z ↦ by
      constructor
      · rintro ⟨D, hD, hDz⟩
        obtain ⟨f, rfl⟩ := mem_principalSubgroup.mp hD
        have hfin : (principalDivisor f).finPart = d := congrArg Prod.fst hDz
        have hinf : (principalDivisor f).infPart = z := congrArg Prod.snd hDz
        have hrel_fin : (principalDivisor (f * f₀⁻¹)).finPart = 0 := by
          rw [principalDivisor_mul, principalDivisor_inv, add_finPart, neg_finPart,
            hfin, hf₀, add_neg_cancel]
        have hprin : toPrincipalIdeal (𝓞 K) K (f * f₀⁻¹) = 1 := by
          have hid : (principalDivisor (f * f₀⁻¹)).fractionalIdeal = 1 := by
            have h0 : principalDivisor (f * f₀⁻¹) =
                ofInfinite (principalDivisor (f * f₀⁻¹)).infPart := by
              conv_lhs =>
                rw [← ofFinite_finPart_add_ofInfinite_infPart (principalDivisor (f * f₀⁻¹))]
              rw [hrel_fin, map_zero, zero_add]
            rw [h0, fractionalIdeal_ofInfinite]
          rwa [fractionalIdeal_principalDivisor, inv_eq_one] at hid
        obtain ⟨u, huK⟩ := exists_ringOfIntegers_unit_of_toPrincipalIdeal_eq_one hprin
        refine ⟨scaleEquiv (negUnitLogHom K (Additive.ofMul u)).val,
          ⟨(negUnitLogHom K (Additive.ofMul u)).val,
            ⟨negUnitLogHom K (Additive.ofMul u), ?_, rfl⟩, rfl⟩, ?_⟩
        · rw [SetLike.mem_coe, ← range_negUnitLogHom]; exact ⟨Additive.ofMul u, rfl⟩
        · ext w
          change (principalDivisor f₀).infPart w +
              (1 / (w.mult : ℝ)) * (negUnitLogHom K (Additive.ofMul u)).val w = z w
          rw [negUnitLogHom_apply_val, toMul_ofMul, huK, ← hinf]
          have hfeq : (principalDivisor f).infPart w =
              (principalDivisor f₀).infPart w - Real.log (w ((f * f₀⁻¹ : Kˣ) : K)) := by
            have hf_mul : f = (f * f₀⁻¹) * f₀ := by rw [mul_assoc, inv_mul_cancel, mul_one]
            conv_lhs => rw [hf_mul]
            rw [principalDivisor_mul, add_infPart, Pi.add_apply, principalDivisor_infPart_apply,
              principalDivisor_infPart_apply]
            ring
          rw [hfeq, principalDivisor_infPart_apply]
          have hm : (w.mult : ℝ) ≠ 0 := InfinitePlace.mult_coe_ne_zero
          field_simp [hm]; ring
      · rintro ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
        rw [SetLike.mem_coe, ← range_negUnitLogHom] at hv
        obtain ⟨u, rfl⟩ := hv
        let uK : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom u.toMul
        have huK_id := toPrincipalIdeal_coe_ringOfIntegers_unit u.toMul
        have huK_fin : (principalDivisor uK).finPart = 0 := by
          ext p
          rw [principalDivisor_finPart_apply, huK_id, Units.val_one, FractionalIdeal.count_one,
            Finsupp.coe_zero, Pi.zero_apply]
        refine ⟨principalDivisor (f₀ * uK), mem_principalSubgroup.mpr ⟨f₀ * uK, rfl⟩, ?_⟩
        rw [equivProd_apply, Prod.mk.injEq]
        refine ⟨by rw [principalDivisor_mul, add_finPart, hf₀, huK_fin, add_zero], ?_⟩
        ext w
        change (principalDivisor (f₀ * uK)).infPart w =
            (principalDivisor f₀).infPart w + (1 / (w.mult : ℝ)) * (negUnitLogHom K u).val w
        rw [principalDivisor_mul, add_infPart, Pi.add_apply, principalDivisor_infPart_apply uK,
          negUnitLogHom_apply_val]
        have hm : (w.mult : ℝ) ≠ 0 := InfinitePlace.mult_coe_ne_zero
        have hcoe : (uK : K) = (u.toMul : K) := rfl
        rw [hcoe]; field_simp [hm]
    refine ⟨{d}, Sᶜ, isOpen_discrete _, hS_closed.isOpen_compl, rfl,
      fun hmem ↦ hdy ((hslice y).mpr hmem), ?_⟩
    rintro ⟨d', z⟩ ⟨hd', hz⟩ hmem
    rw [Set.mem_singleton_iff] at hd'; subst hd'
    exact hz ((hslice z).mp hmem)
  · refine ⟨{d}, Set.univ, isOpen_discrete _, isOpen_univ, rfl, trivial, ?_⟩
    rintro ⟨d', z⟩ ⟨hd', _⟩ ⟨D, hD, hDz⟩
    obtain ⟨f, rfl⟩ := mem_principalSubgroup.mp hD
    rw [Set.mem_singleton_iff] at hd'; subst hd'
    exact hex ⟨f, congrArg Prod.fst hDz⟩

end Topology

end ArakelovDivisor

end NumberField
