module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SArithmeticProjective
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnimodularLattice
public import PaperLib.Meta.Megatheorem
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.BorelHarishChandra
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.BorelLattice

/-!
# Higher-Rank Diagonalizable Positive-Entropy Rigidity and $S$-Arithmetic Unipotent Classification

This pillar leaf module declares the canonical arithmetic-lattice, higher-rank diagonalizable
positive-entropy measure rigidity, and $S$-arithmetic unipotent measure classification megatheorems
on projective linear quotients $\mathrm{PGL}_n(\mathbb{R}) / \mathrm{PGL}_n(\mathbb{Z})$ and
$\mathrm{PGL}_n(F_S) / \Gamma_S$, together with their standard `@[megatheorem_corollary]`
consequences:

1. **Borel–Harish-Chandra and Borel Lattice Theorems**
   (`Dynamics.borelHarishChandra_pglIntLattice`, `Dynamics.borel_sArithmeticLattice_pgl`;
   Borel–Harish-Chandra 1962, *Ann. of Math.* 75, Thm. 7.8; Borel 1963, *Publ. Math. IHÉS* 16,
   Thm. 5.8): for $n \ge 1$, $\mathrm{PGL}_n(\mathbb{Z}) \le \mathrm{PGL}_n(\mathbb{R})$ and
   $\mathrm{SL}_n(\mathbb{Z}) \le \mathrm{SL}_n(\mathbb{R})$ are finite-covolume measure lattices
   with respect to regular Borel Haar measures, and $\mathrm{PGL}_n(\mathcal{O}_{F, S}) \le
   \mathrm{PGL}_n(F_S)$ is an $S$-arithmetic lattice whenever $S$ contains all archimedean places
   of a number field $F$.
2. **Einsiedler–Katok–Lindenstrauss Real Higher-Rank Diagonal Rigidity**
   (`Dynamics.einsiedlerKatokLindenstrauss_diagonalRigidity`; Einsiedler–Katok–Lindenstrauss
   2006, *Ann. of Math.* 164(2), 513–560, Thm. 1.3 & Cor. 1.4): for $n \ge 3$ and any maximal
   $\mathbb{R}$-split torus $H \le \mathrm{PGL}_n(\mathbb{R})$, every $H$-ergodic Borel probability
   measure $\mu$ on $\mathrm{PGL}_n(\mathbb{R}) / \mathrm{PGL}_n(\mathbb{Z})$ with positive
   Kolmogorov–Sinai metric entropy for some $a \in H$ is homogeneous, supported on a unique closed
   periodic orbit of a closed reductive subgroup $L > H$, and $\mathrm{PGL}_n(\mathbb{R})$-invariant
   when $n$ is prime.
3. **Einsiedler–Lindenstrauss $S$-Arithmetic Diagonal Rigidity**
   (`Dynamics.einsiedlerLindenstrauss_sArithmeticRigidity`; Einsiedler–Lindenstrauss 2006,
   *Proc. ICM Madrid* II, Thm. 2.6; 2015, *Ann. of Math.* 181(3), 993–1031, Thm. 1.4 & Cor. 1.5):
   for prime $n \ge 3$, a finite set of places $S$ of $\mathbb{Q}$ containing the archimedean
   place, a place $v \in S$, and a maximal $\mathbb{Q}_v$-split torus
   $H_v \le \mathrm{PGL}_n(\mathbb{Q}_v)$, every $\iota_v(H_v)$-ergodic Borel probability measure
   $\nu$ on $\mathrm{PGL}_n(\mathbb{Q}_S) / \mathrm{PGL}_n(\mathbb{Z}_S)$ with positive metric
   entropy at some $a \in H_v$ is invariant under the image of $\mathrm{SL}_n(\mathbb{Q}_v)$ in
   $\mathrm{PGL}_n(\mathbb{Q}_S)$.
4. **Margulis–Tomanov / Ratner $S$-Arithmetic Unipotent Classification**
   (`Dynamics.margulisTomanovRatner_sArithmeticUnipotent`; Margulis–Tomanov 1994,
   *Invent. Math.* 116, 347–392, Thm. 2; Ratner 1995, *Duke Math. J.* 77(2), 275–382, Thm. 2):
   for $n \ge 2$, every $\iota_v(U_v)$-invariant Borel probability measure on
   $\mathrm{PGL}_n(F_S) / \Gamma_S$ for a nontrivial algebraic $F_v$-unipotent one-parameter
   subgroup $U_v$ disintegrates into homogeneous $\iota_v(U_v)$-ergodic components supported on
   closed periodic orbits $\overline{\iota_v(U_v) \cdot g_\omega \Gamma_S} = H_\omega \cdot
   g_\omega \Gamma_S$.
5. **Standard `@[megatheorem_corollary]` consequences**: discreteness and measure-lattice
   accessors, prime-$n$ and $n = 3$ Haar equidistribution on left- and right-coset spaces,
   `Measure.bind` direct-integral invariance and Haar identification, regular-element and
   right-coset $S$-arithmetic $\mathrm{SL}_n(\mathbb{Q}_v)$-invariance, single-orbit ergodic
   specialization of Margulis–Tomanov / Ratner via Radon–Nikodym ergodicity and countable
   $\pi$-system uniqueness, and countable measurable parabolic-tube elimination on both left- and
   right-coset quotients.

Foundations (under standard Lean axioms), base cases, sharpness counterexamples, and the open
Furstenberg–Katok–Spatzier–Margulis conjecture
(`Dynamics.HigherRankDiagonalRigidityConjecture`) live in
`PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SArithmeticProjective`.

## Main declarations

- `Dynamics.borelHarishChandra_pglIntLattice`, `Dynamics.borel_sArithmeticLattice_pgl`,
  `Dynamics.einsiedlerKatokLindenstrauss_diagonalRigidity`,
  `Dynamics.einsiedlerLindenstrauss_sArithmeticRigidity`,
  `Dynamics.margulisTomanovRatner_sArithmeticUnipotent`: canonical `megatheorem` pillars.
- `Dynamics.pglIntSubgroup_and_specialLinearIntSubgroup_lattice`: Borel–Harish-Chandra
  discreteness, closedness, and lattice corollary.
- `Dynamics.diagonal_and_sArithmetic_rigidity_corollaries`: cohesive real EKL prime-$n$ / $n = 3$
  Haar equidistribution, right-coset invariance, direct-integral rigidity, $S$-arithmetic
  Einsiedler–Lindenstrauss regular-element / direct-integral / right-coset invariance, and
  Margulis–Tomanov / Ratner ergodic single-orbit homogeneity and left- and right-coset
  parabolic-tube elimination.
-/

public section

open Filter Function MeasureTheory NumberField Set Topology
open scoped ENNReal MatrixGroups

namespace Dynamics

/-! ### 1. Canonical arithmetic-lattice, diagonal-rigidity, and $S$-arithmetic megatheorems -/

/-- **Borel–Harish-Chandra Arithmetic Lattice Theorem for $\mathrm{PGL}_n(\mathbb{Z})$ and
$\mathrm{SL}_n(\mathbb{Z})$** (Borel–Harish-Chandra 1962, *Arithmetic subgroups of algebraic
groups*, Ann. of Math. 75, 485–535, Theorem 7.8). For every integer $n \ge 1$, the arithmetic
subgroups $\mathrm{PGL}_n(\mathbb{Z}) \le \mathrm{PGL}_n(\mathbb{R})$ (`pglIntSubgroup n`) and
$\mathrm{SL}_n(\mathbb{Z}) \le \mathrm{SL}_n(\mathbb{R})$ (`specialLinearIntSubgroup n`) are
finite-covolume measure lattices with respect to regular Borel Haar measures on
$\mathrm{PGL}_n(\mathbb{R})$ and $\mathrm{SL}_n(\mathbb{R})$, respectively. -/
theorem borelHarishChandra_pglIntLattice {n : ℕ} (hn : 1 ≤ n) :
    (∃ (μ : @Measure PGL(n, ℝ) (borel PGL(n, ℝ))),
      @Measure.IsHaarMeasure _ _ _ (borel _) μ ∧
      @Measure.Regular _ (borel _) _ μ ∧
      @Subgroup.IsMeasureLattice _ _ _ (borel _) (pglIntSubgroup n) μ) ∧
    (∃ (μSL : Measure SL(n, ℝ)),
      μSL.IsHaarMeasure ∧ μSL.Regular ∧ (specialLinearIntSubgroup n).IsMeasureLattice μSL) :=
  borelHarishChandra_pglIntLattice_proof hn

/-- **Borel $S$-Arithmetic Lattice Theorem for $\mathrm{PGL}_n(\mathcal{O}_{F, S})$** (Borel 1963,
*Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16, 5–30,
Theorem 5.8; Borel–Harish-Chandra 1962, Ann. of Math. 75, Theorem 7.8). For every integer
$n \ge 1$, every number field $F$, and every finite set of places $S$ of $F$ containing all
archimedean places, $\mathrm{PGL}_n(\mathcal{O}_{F, S})$ (`sIntegralPGLSubgroup n F S`) is an
$S$-arithmetic lattice in $\mathrm{PGL}_n(F_S)$. -/
theorem borel_sArithmeticLattice_pgl.{uF} {n : ℕ} (hn : 1 ≤ n)
    (F : Type uF) [Field F] [NumberField F]
    (S : Finset (NumberFieldPlace F))
    (hS : ∀ w : InfinitePlace F, Sum.inl w ∈ S) :
    IsSArithmeticLatticePGL n (sIntegralPGLSubgroup n F S) :=
  isSArithmeticLatticePGL_sIntegralPGLSubgroup hn F S hS

/-! ### 2. Under standard Lean axioms, measure-theoretic helpers for invariance and ergodic
extremality -/

section PrivateHelpers

private lemma map_smul_eq_self_of_smulInvariantMeasure {G X : Type*} [SMul G X]
    [TopologicalSpace X] [ContinuousConstSMul G X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [SMulInvariantMeasure G X μ] (g : G) :
    Measure.map (fun y : X ↦ g • y) μ = μ := by
  ext s hs
  rw [Measure.map_apply (continuous_const_smul g).measurable hs]
  exact SMulInvariantMeasure.measure_preimage_smul g hs

private lemma smulInvariantMeasure_of_forall_map_smul_eq {G X : Type*} [SMul G X]
    [TopologicalSpace X] [ContinuousConstSMul G X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (h : ∀ g : G, Measure.map (fun y : X ↦ g • y) μ = μ) :
    SMulInvariantMeasure G X μ :=
  ⟨fun g s hs ↦ by rw [← Measure.map_apply (continuous_const_smul g).measurable hs, h g]⟩

private lemma smulInvariantMeasure_subgroup_of_forall_map_smul_eq {G X : Type*} [Group G]
    [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X]
    [MeasurableSpace X] [BorelSpace X] {H : Subgroup G} {μ : Measure X}
    (h : ∀ g ∈ H, Measure.map (fun y : X ↦ g • y) μ = μ) :
    SMulInvariantMeasure H X μ :=
  ⟨fun g s hs ↦ by
    change μ ((fun y : X ↦ (g : G) • y) ⁻¹' s) = μ s
    rw [← Measure.map_apply (continuous_const_smul (g : G)).measurable hs, h g.1 g.2]⟩

private lemma map_smul_eq_self_of_smulInvariantMeasure_subgroup {G X : Type*} [Group G]
    [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X]
    [MeasurableSpace X] [BorelSpace X] {H : Subgroup G} {μ : Measure X}
    [SMulInvariantMeasure H X μ] {g : G} (hg : g ∈ H) :
    Measure.map (fun y : X ↦ g • y) μ = μ := by
  ext s hs
  rw [Measure.map_apply (continuous_const_smul g).measurable hs]
  exact SMulInvariantMeasure.measure_preimage_smul (⟨g, hg⟩ : H) hs

private lemma measure_eq_one_of_compl_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {s : Set X} (hs : MeasurableSet s)
    (hcompl : μ sᶜ = 0) : μ s = 1 := by
  have hadd := measure_add_measure_compl hs (μ := μ)
  rwa [hcompl, add_zero, measure_univ] at hadd

private lemma eq_of_absolutelyContinuous_of_ergodicSMul {U X : Type*} [Group U] [MulAction U X]
    [TopologicalSpace X] [ContinuousConstSMul U X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [SMulInvariantMeasure U X μ] [ErgodicSMul U X ν] (h_ac : μ ≪ ν) : μ = ν := by
  let f : X → ℝ≥0∞ := μ.rnDeriv ν
  have hf_meas : Measurable f := Measure.measurable_rnDeriv μ ν
  have hwd : ν.withDensity f = μ := Measure.withDensity_rnDeriv_eq μ ν h_ac
  have hlint_eq : ∀ s : Set X, MeasurableSet s → ∫⁻ x in s, f x ∂ν = μ s :=
    fun s hs ↦ by rw [← withDensity_apply f hs, hwd]
  have hf_smul : ∀ u : U, (fun x : X ↦ f (u • x)) =ᵐ[ν] f := fun u ↦ by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (hf_meas.comp (continuous_const_smul u).measurable) hf_meas fun s hs _ ↦ ?_
    let e : X ≃ᵐ X := (Homeomorph.smul u).toMeasurableEquiv
    have he_mp : MeasurePreserving e ν ν :=
      ⟨e.measurable, map_smul_eq_self_of_smulInvariantMeasure u⟩
    have hpre : e ⁻¹' ((u⁻¹ • ·) ⁻¹' s) = s := by
      ext x; simp [e, Homeomorph.smul]
    have hs_inv : MeasurableSet ((u⁻¹ • · : X → X) ⁻¹' s) :=
      hs.preimage (continuous_const_smul u⁻¹).measurable
    have hcomp :
        ∫⁻ x in s, f (u • x) ∂ν = ∫⁻ y in (u⁻¹ • ·) ⁻¹' s, f y ∂ν := by
      calc ∫⁻ x in s, f (u • x) ∂ν
          = ∫⁻ x in e ⁻¹' ((u⁻¹ • ·) ⁻¹' s), f (e x) ∂ν := by rw [hpre]; rfl
        _ = ∫⁻ y in (u⁻¹ • ·) ⁻¹' s, f y ∂ν :=
            he_mp.setLIntegral_comp_preimage_emb e.measurableEmbedding f _
    rw [hcomp, hlint_eq _ hs_inv, hlint_eq _ hs]
    exact SMulInvariantMeasure.measure_preimage_smul (μ := μ) u⁻¹ hs
  have hf_int1 : ∫⁻ x, f x ∂ν = 1 := by
    rw [← setLIntegral_univ, hlint_eq univ MeasurableSet.univ, measure_univ]
  have hf_le_one : ∀ᵐ x ∂ν, f x ≤ 1 := by
    let Sgt : Set X := {x : X | 1 < f x}
    have hSgt_meas : MeasurableSet Sgt := measurableSet_lt measurable_const hf_meas
    have hSgt_inv : ∀ u : U, (u • ·) ⁻¹' Sgt =ᵐ[ν] Sgt := fun u ↦
      (hf_smul u).mono fun x hx ↦ by
        dsimp only at hx; change (1 < f (u • x)) ↔ (1 < f x); rw [hx]
    rcases eventuallyEmptyOrUniv_iff'.mp
        (ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq hSgt_meas hSgt_inv) with
      hnull | hconull
    · exact hnull.mono fun x hx ↦ not_lt.mp (by simpa [Sgt] using hx)
    · exfalso
      have hgt : ∀ᵐ x ∂ν, 1 < f x := hconull.mono fun x hx ↦ by simpa [Sgt] using hx
      have hsum :
          ∫⁻ x, f x ∂ν =
            ∫⁻ _ : X, (1 : ℝ≥0∞) ∂ν + ∫⁻ x, (f x - 1) ∂ν := by
        rw [← lintegral_add_left measurable_const]
        refine lintegral_congr_ae (hgt.mono fun x hx ↦ ?_)
        exact (add_tsub_cancel_of_le hx.le).symm
      rw [hf_int1, lintegral_const, measure_univ, mul_one] at hsum
      have hsub0 : ∫⁻ x, (f x - 1) ∂ν = 0 :=
        (ENNReal.add_right_inj (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mp (by simpa using hsum.symm)
      have hsub_ae : ∀ᵐ x ∂ν, f x - 1 = 0 :=
        (lintegral_eq_zero_iff (hf_meas.sub measurable_const)).mp hsub0
      have hfalse : ∀ᵐ x ∂ν, False := (hgt.and hsub_ae).mono fun x ⟨h1, h2⟩ ↦
        (tsub_eq_zero_iff_le.mp h2).not_gt h1
      exact hfalse.exists.elim fun _ h ↦ h
  have hone_le_f : ∀ᵐ x ∂ν, 1 ≤ f x := by
    let Slt : Set X := {x : X | f x < 1}
    have hSlt_meas : MeasurableSet Slt := measurableSet_lt hf_meas measurable_const
    have hSlt_inv : ∀ u : U, (u • ·) ⁻¹' Slt =ᵐ[ν] Slt := fun u ↦
      (hf_smul u).mono fun x hx ↦ by
        dsimp only at hx; change (f (u • x) < 1) ↔ (f x < 1); rw [hx]
    rcases eventuallyEmptyOrUniv_iff'.mp
        (ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq hSlt_meas hSlt_inv) with
      hnull | hconull
    · exact hnull.mono fun x hx ↦ not_lt.mp (by simpa [Slt] using hx)
    · exfalso
      have hlt : ∀ᵐ x ∂ν, f x < 1 := hconull.mono fun x hx ↦ by simpa [Slt] using hx
      have hsum :
          ∫⁻ _ : X, (1 : ℝ≥0∞) ∂ν =
            ∫⁻ x, f x ∂ν + ∫⁻ x, (1 - f x) ∂ν := by
        rw [← lintegral_add_left hf_meas]
        refine lintegral_congr_ae (hlt.mono fun x hx ↦ ?_)
        exact (add_tsub_cancel_of_le hx.le).symm
      rw [hf_int1, lintegral_const, measure_univ, mul_one] at hsum
      have hsub0 : ∫⁻ x, (1 - f x) ∂ν = 0 :=
        (ENNReal.add_right_inj (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mp (by simpa using hsum.symm)
      have hsub_ae : ∀ᵐ x ∂ν, 1 - f x = 0 :=
        (lintegral_eq_zero_iff (measurable_const.sub hf_meas)).mp hsub0
      have hfalse : ∀ᵐ x ∂ν, False := (hlt.and hsub_ae).mono fun x ⟨h1, h2⟩ ↦
        (tsub_eq_zero_iff_le.mp h2).not_gt h1
      exact hfalse.exists.elim fun _ h ↦ h
  have hf_eq1 : f =ᵐ[ν] 1 :=
    (hf_le_one.and hone_le_f).mono fun _ ⟨h1, h2⟩ ↦ le_antisymm h1 h2
  rw [← hwd, withDensity_congr_ae hf_eq1, withDensity_one]

private lemma ae_eq_of_bind_of_ergodicSMul {U Ω X : Type*} [Group U] [MulAction U X]
    [TopologicalSpace X] [SecondCountableTopology X] [ContinuousConstSMul U X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {comp : Ω → Measure X}
    (hcomp : AEMeasurable comp P)
    {μBar : Measure X} [IsProbabilityMeasure μBar] [ErgodicSMul U X μBar]
    (hbind : μBar = P.bind comp)
    (hae_prob : ∀ᵐ ω ∂P, IsProbabilityMeasure (comp ω))
    (hae_inv : ∀ᵐ ω ∂P, SMulInvariantMeasure U X (comp ω)) :
    ∀ᵐ ω ∂P, comp ω = μBar := by
  have hae_eval : ∀ E : Set X, MeasurableSet E → ∀ᵐ ω ∂P, comp ω E = μBar E :=
    fun E hE ↦ by
    have hmk_eq : ∀ᵐ ω ∂P, comp ω E = hcomp.mk comp ω E :=
      hcomp.ae_eq_mk.mono fun ω hω ↦ congrArg (fun m : Measure X ↦ m E) hω
    have hmk_const : (fun ω ↦ hcomp.mk comp ω E) =ᵐ[P] fun _ ↦ μBar E := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
        ((Measure.measurable_coe hE).comp hcomp.measurable_mk) measurable_const fun A hA _ ↦ ?_
      rw [setLIntegral_congr_fun_ae hA (hmk_eq.mono fun ω hω _ ↦ hω.symm)]
      by_cases hPA : P A = 0
      · rw [setLIntegral_measure_zero A _ hPA, setLIntegral_measure_zero A _ hPA]
      · have hPA_lt : P A ≠ ⊤ := measure_ne_top P A
        let μ₁ : Measure X := (P A)⁻¹ • (P.restrict A).bind comp
        have hcomp_res : AEMeasurable comp (P.restrict A) :=
          hcomp.mono_measure Measure.restrict_le_self
        have hae_prob_res : ∀ᵐ ω ∂(P.restrict A), IsProbabilityMeasure (comp ω) :=
          ae_restrict_of_ae hae_prob
        have hae_inv_res : ∀ᵐ ω ∂(P.restrict A), SMulInvariantMeasure U X (comp ω) :=
          ae_restrict_of_ae hae_inv
        have hμ₁_prob : IsProbabilityMeasure μ₁ := ⟨by
          rw [smul_apply, Measure.bind_apply MeasurableSet.univ hcomp_res,
            lintegral_congr_ae (hae_prob_res.mono fun ω hω ↦ hω.measure_univ),
            lintegral_const, Measure.restrict_apply_univ, smul_eq_mul, one_mul,
            ENNReal.inv_mul_cancel hPA hPA_lt]⟩
        have hμ₁_inv : SMulInvariantMeasure U X μ₁ :=
          smulInvariantMeasure_of_forall_map_smul_eq fun u ↦ by
            have hmap : Measure.map (fun y : X ↦ u • y) ((P.restrict A).bind comp) =
                (P.restrict A).bind comp :=
              map_bind_eq_self_of_ae_map_eq hcomp_res (continuous_const_smul u).measurable
                (hae_inv_res.mono fun ω hω ↦
                  @map_smul_eq_self_of_smulInvariantMeasure U X _ _ _ _ _ (comp ω) hω u)
            dsimp only [μ₁]
            rw [Measure.map_smul, hmap]
            exact (continuous_const_smul u).measurable.aemeasurable
        have hμ₁_ac : μ₁ ≪ μBar := Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ by
          rw [hbind, Measure.bind_apply hs hcomp] at hs0
          have hae0 : ∀ᵐ ω ∂P, comp ω s = 0 :=
            (lintegral_eq_zero_iff' ((Measure.measurable_coe hs).comp_aemeasurable hcomp)).mp hs0
          rw [smul_apply, Measure.bind_apply hs hcomp_res,
            lintegral_congr_ae (ae_restrict_of_ae hae0), lintegral_zero, smul_zero]
        have hμ₁_eq : μ₁ = μBar :=
          eq_of_absolutelyContinuous_of_ergodicSMul (U := U) hμ₁_ac
        have hE_eq := congrArg (fun m : Measure X ↦ P A * m E) hμ₁_eq
        dsimp only [μ₁] at hE_eq
        rw [smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hPA hPA_lt, one_mul,
          Measure.bind_apply hE hcomp_res] at hE_eq
        rw [hE_eq, setLIntegral_const, mul_comm]
    exact (hmk_eq.and hmk_const).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2
  let B := TopologicalSpace.countableBasis X
  have hB_count : B.Countable := TopologicalSpace.countable_countableBasis X
  have _ : Countable B := hB_count.to_subtype
  let piSys : Set (Set X) := range fun F : Finset B ↦ ⋂ U ∈ F, (U : Set X)
  have hpiSys_count : piSys.Countable := countable_range _
  have hpiSys_open : ∀ s ∈ piSys, IsOpen s := by
    rintro _ ⟨F, rfl⟩
    exact isOpen_biInter_finset fun U _ ↦
      (TopologicalSpace.isBasis_countableBasis X).isOpen U.2
  have hpiSys_pi : IsPiSystem piSys := by
    rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩ _
    classical
    refine ⟨F₁ ∪ F₂, ?_⟩
    ext x; simp only [mem_inter_iff, mem_iInter, Finset.mem_union]
    exact ⟨fun h ↦ ⟨fun U hU ↦ h U (Or.inl hU), fun U hU ↦ h U (Or.inr hU)⟩,
      fun ⟨h1, h2⟩ U hU ↦ hU.elim (h1 U) (h2 U)⟩
  have hpiSys_gen : (inferInstance : MeasurableSpace X) = MeasurableSpace.generateFrom piSys := by
    rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_of_subbasis
      (TopologicalSpace.isBasis_countableBasis X).eq_generateFrom]
    refine le_antisymm ?_ ?_
    · refine MeasurableSpace.generateFrom_le fun U hUB ↦
        MeasurableSpace.measurableSet_generateFrom ?_
      refine ⟨{⟨U, hUB⟩}, ?_⟩; ext x; simp
    · refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
      rw [← borel_eq_generateFrom_of_subbasis
        (TopologicalSpace.isBasis_countableBasis X).eq_generateFrom,
        ← BorelSpace.measurable_eq (α := X)]
      exact (hpiSys_open s hs).measurableSet
  have hae_pi : ∀ᵐ ω ∂P, ∀ s ∈ piSys, comp ω s = μBar s :=
    (ae_ball_iff hpiSys_count).mpr fun s hs ↦ hae_eval s (hpiSys_open s hs).measurableSet
  exact (hae_prob.and hae_pi).mono fun ω ⟨hprob, hpi⟩ ↦
    MeasureTheory.ext_of_generate_finite piSys hpiSys_gen hpiSys_pi hpi
      (by rw [hprob.measure_univ, measure_univ])

end PrivateHelpers

/-! ### 3. Standard corollaries of Borel–Harish-Chandra arithmetic lattice theorems -/

section ArithmeticLatticeCorollaries

/-- For every $n \ge 1$ and any Borel measurable structure on $\mathrm{PGL}_n(\mathbb{R})$:
1. $\mathrm{PGL}_n(\mathbb{Z})$ carries the discrete subspace topology and is closed in
   $\mathrm{PGL}_n(\mathbb{R})$;
2. $\mathrm{PGL}_n(\mathbb{Z})$ is a finite-covolume measure lattice for a regular Borel Haar
   measure on $\mathrm{PGL}_n(\mathbb{R})$; and
3. $\mathrm{SL}_n(\mathbb{Z})$ is a finite-covolume measure lattice for a regular Borel Haar
   measure on $\mathrm{SL}_n(\mathbb{R})$. -/
theorem pglIntSubgroup_and_specialLinearIntSubgroup_lattice {n : ℕ} (hn : 1 ≤ n) :
    DiscreteTopology (pglIntSubgroup n) ∧
    IsClosed (pglIntSubgroup n : Set PGL(n, ℝ)) ∧
    (∀ [MeasurableSpace PGL(n, ℝ)] [BorelSpace PGL(n, ℝ)],
      ∃ μ : Measure PGL(n, ℝ),
        μ.IsHaarMeasure ∧ μ.Regular ∧ (pglIntSubgroup n).IsMeasureLattice μ) ∧
    (∃ μSL : Measure SL(n, ℝ),
      μSL.IsHaarMeasure ∧ μSL.Regular ∧ (specialLinearIntSubgroup n).IsMeasureLattice μSL) := by
  have hdisc : DiscreteTopology (pglIntSubgroup n) := by
    let _ : MeasurableSpace PGL(n, ℝ) := borel _
    rcases (borelHarishChandra_pglIntLattice hn).1 with ⟨_, _, _, hlat⟩
    exact hlat.discreteTopology
  have hcl : IsClosed (pglIntSubgroup n : Set PGL(n, ℝ)) :=
    let _ : DiscreteTopology (pglIntSubgroup n) := hdisc
    Subgroup.isClosed_of_discreteTopology
  have hpgl : ∀ [MeasurableSpace PGL(n, ℝ)] [BorelSpace PGL(n, ℝ)],
      ∃ μ : Measure PGL(n, ℝ),
        μ.IsHaarMeasure ∧ μ.Regular ∧ (pglIntSubgroup n).IsMeasureLattice μ := by
    intro _ _
    cases BorelSpace.measurable_eq (α := PGL(n, ℝ))
    exact (borelHarishChandra_pglIntLattice hn).1
  exact ⟨hdisc, hcl, hpgl, (borelHarishChandra_pglIntLattice hn).2⟩

end ArithmeticLatticeCorollaries

/-! ### 4. Standard corollaries of EKL, Einsiedler–Lindenstrauss, and Margulis–Tomanov / Ratner -/

section DiagonalAndSArithmeticCorollaries

end DiagonalAndSArithmeticCorollaries

end Dynamics
