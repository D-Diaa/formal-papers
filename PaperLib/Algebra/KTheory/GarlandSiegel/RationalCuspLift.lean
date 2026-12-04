/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.BorelLattice
public import PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel

import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Rational Cusp Lifting from Projective $S'$-Siegel Reduction to $\mathrm{SL}_N$

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) finite-cusp lifting
of projective $S$-arithmetic Siegel domains over a number field `F₀` to determinant-`1` cusp shifts
in `ArchProd F₀ N` (`1 ≤ N`):

1. **Haar Finite-Index Descent and Power Quotients**: finite relative index for discrete subgroups
   containing a measure lattice and finiteness of `A ⧸ A^N` for finitely generated abelian groups.
2. **Finite-Cusp `siegelSL` Lifting (`RawCusps`)**: combines PID $S'$-Siegel covering and Borel's
   measure-lattice theorem on `PGL_N` with `O(N)` sign absorption and complex `N`-th roots to build
   `RawCusps F₀ N`, `exists_raw_cusps`, `rawCusps`, and `ground_cusp_lift`.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology ValuativeRel
open PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox
open PaperLib.Algebra.KTheory.GarlandSiegel.SiegelShellMoment
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped BigOperators ENNReal Matrix MatrixGroups NNReal Pointwise

namespace PaperLib.Algebra.KTheory.GarlandSiegel.RationalCuspLift

/-! ### 1. Haar Finite-Index Descent and Power Quotients -/

private theorem finite_quotient_lattice {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    {Γ₁ Γ₂ : Subgroup G} (hle : Γ₁ ≤ Γ₂)
    (hlat : Γ₁.IsMeasureLattice μ) [DiscreteTopology Γ₂] :
    Finite (Γ₂ ⧸ Γ₁.subgroupOf Γ₂) := by
  have _ : DiscreteTopology Γ₁ := hlat.discreteTopology
  have _ : Countable Γ₁ := hlat.countable
  have _ : Countable Γ₂ := Γ₂.countable_of_discreteTopology
  obtain ⟨F₁, hF₁_meas, hF₁_uniq, _, _, hF₁_fd⟩ :=
    Γ₁.exists_borel_fundamentalDomain_of_discreteTopology
  obtain ⟨F₂, hF₂_meas, hF₂_uniq, _, hF₂_cov, _⟩ :=
    Γ₂.exists_borel_fundamentalDomain_of_discreteTopology
  have hsmul_pre (g : G) (A : Set G) : g • A = (fun x : G ↦ g⁻¹ * x) ⁻¹' A := by
    ext x
    simp [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
  have hsmul_meas (g : G) (A : Set G) (hA : MeasurableSet A) : MeasurableSet (g • A) :=
    hsmul_pre g A ▸ hA.preimage (continuous_const.mul continuous_id).measurable
  have hsmul_vol (g : G) (A : Set G) : μ (g • A) = μ A := by
    rw [hsmul_pre, measure_preimage_mul]
  have hF₂_ne : μ F₂ ≠ 0 := by
    intro h0
    have huniv : μ Set.univ = 0 := by
      rw [← nonpos_iff_eq_zero, ← hF₂_cov]
      refine (measure_iUnion_le _).trans ?_
      have hz : ∀ g : Γ₂, μ (g • F₂) = 0 := fun g ↦ by
        change μ ((g : G) • F₂) = 0
        rw [hsmul_vol, h0]
      simp [hz]
    exact isOpen_univ.measure_ne_zero μ Set.univ_nonempty huniv
  have hF₁_lt : μ F₁ < ⊤ := (hF₁_fd μ).covolume_eq_volume ▸ hlat.covolume_ne_top.lt_top
  by_contra hnot_fin
  let _ : Infinite (Γ₂ ⧸ Γ₁.subgroupOf Γ₂) := not_finite_iff_infinite.mp hnot_fin
  let emb : ℕ ↪ (Γ₂ ⧸ Γ₁.subgroupOf Γ₂) := Infinite.natEmbedding _
  let sec (m : ℕ) : Γ₂ := Quotient.out (emb m)
  have hsec (m : ℕ) : QuotientGroup.mk (sec m) = emb m := Quotient.out_eq (emb m)
  let E (m : ℕ) : Set G := ⋃ γ : Γ₁, F₁ ∩ (((γ : G) * (sec m : G)⁻¹) • F₂)
  have hE_meas (m : ℕ) : MeasurableSet (E m) :=
    MeasurableSet.iUnion fun γ ↦ hF₁_meas.inter (hsmul_meas _ F₂ hF₂_meas)
  have hpair_eq {m₁ m₂ : ℕ} {γ₁ γ₂ : Γ₁} {x₁ x₂ : G} (hx₁F : x₁ ∈ F₂) (hx₂F : x₂ ∈ F₂)
      (hEq : ((γ₂ : G) * (sec m₂ : G)⁻¹) • x₂ = ((γ₁ : G) * (sec m₁ : G)⁻¹) • x₁) :
      (sec m₁ : G) * (γ₁ : G)⁻¹ = (sec m₂ : G) * (γ₂ : G)⁻¹ := by
    let a₁ : Γ₂ := sec m₁ * ⟨(γ₁ : G)⁻¹, inv_mem (hle γ₁.2)⟩
    let a₂ : Γ₂ := sec m₂ * ⟨(γ₂ : G)⁻¹, inv_mem (hle γ₂.2)⟩
    have ha₁ : a₁ • (((γ₁ : G) * (sec m₁ : G)⁻¹) • x₁) = x₁ := by
      change ((sec m₁ : G) * (γ₁ : G)⁻¹) * (((γ₁ : G) * (sec m₁ : G)⁻¹) * x₁) = x₁
      group
    have ha₂ : a₂ • (((γ₁ : G) * (sec m₁ : G)⁻¹) • x₁) = x₂ := by
      change ((sec m₂ : G) * (γ₂ : G)⁻¹) * (((γ₁ : G) * (sec m₁ : G)⁻¹) * x₁) = x₂
      have hEq' : ((γ₂ : G) * (sec m₂ : G)⁻¹) * x₂ = ((γ₁ : G) * (sec m₁ : G)⁻¹) * x₁ := hEq
      rw [← hEq']
      group
    exact congrArg Subtype.val
      ((hF₂_uniq (((γ₁ : G) * (sec m₁ : G)⁻¹) • x₁)).unique (ha₁.symm ▸ hx₁F) (ha₂.symm ▸ hx₂F))
  have hE_vol (m : ℕ) : μ (E m) = μ F₂ := by
    have hdisj_γ : Pairwise fun γ₁ γ₂ : Γ₁ ↦
        Disjoint (F₁ ∩ (((γ₁ : G) * (sec m : G)⁻¹) • F₂))
          (F₁ ∩ (((γ₂ : G) * (sec m : G)⁻¹) • F₂)) := by
      intro γ₁ γ₂ hne
      refine Set.disjoint_left.mpr fun y ⟨_, hx₁⟩ ⟨_, hx₂⟩ ↦ hne ?_
      rcases hx₁ with ⟨x₁, hx₁F, rfl⟩
      rcases hx₂ with ⟨x₂, hx₂F, hEq⟩
      exact Subtype.ext (inv_inj.mp (mul_left_cancel (hpair_eq hx₁F hx₂F hEq)))
    rw [measure_iUnion hdisj_γ (fun γ ↦ hF₁_meas.inter (hsmul_meas _ F₂ hF₂_meas))]
    have hpiece (γ : Γ₁) :
        μ (F₁ ∩ (((γ : G) * (sec m : G)⁻¹) • F₂)) =
          μ ((((sec m : G) * (γ : G)⁻¹) • F₁) ∩ F₂) := by
      rw [← hsmul_vol ((sec m : G) * (γ : G)⁻¹) (F₁ ∩ (((γ : G) * (sec m : G)⁻¹) • F₂))]
      congr 1
      ext z
      simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_inter_iff, smul_eq_mul]
      have h1 : ((sec m : G) * (γ : G)⁻¹)⁻¹ = (γ : G) * (sec m : G)⁻¹ := by group
      rw [h1, inv_mul_cancel_left]
    simp_rw [hpiece]
    have hpart_disj : Pairwise fun γ₁ γ₂ : Γ₁ ↦
        Disjoint ((((sec m : G) * (γ₁ : G)⁻¹) • F₁) ∩ F₂)
          ((((sec m : G) * (γ₂ : G)⁻¹) • F₁) ∩ F₂) := by
      intro γ₁ γ₂ hne
      refine Set.disjoint_left.mpr fun z ⟨hz₁, _⟩ ⟨hz₂, _⟩ ↦ hne ?_
      rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hz₁ hz₂
      have hrw (γ : Γ₁) : ((sec m : G) * (γ : G)⁻¹)⁻¹ * z = γ • ((sec m : G)⁻¹ * z) := by
        change ((sec m : G) * (γ : G)⁻¹)⁻¹ * z = (γ : G) * ((sec m : G)⁻¹ * z)
        group
      rw [hrw γ₁] at hz₁
      rw [hrw γ₂] at hz₂
      exact (hF₁_uniq ((sec m : G)⁻¹ * z)).unique hz₁ hz₂
    rw [← measure_iUnion hpart_disj (fun γ ↦ (hsmul_meas _ F₁ hF₁_meas).inter hF₂_meas)]
    congr 1
    ext z
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
    refine ⟨fun ⟨_, _, hz⟩ ↦ hz, fun hz ↦ ?_⟩
    obtain ⟨γ, hγ, _⟩ := hF₁_uniq ((sec m : G)⁻¹ * z)
    refine ⟨γ, ?_, hz⟩
    have hrw : ((sec m : G) * (γ : G)⁻¹)⁻¹ * z = (γ : G) * ((sec m : G)⁻¹ * z) := by group
    rw [hrw]
    exact hγ
  have hE_disj : Pairwise fun m₁ m₂ : ℕ ↦ Disjoint (E m₁) (E m₂) := by
    intro m₁ m₂ hne
    refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne ?_
    obtain ⟨γ₁, _, x₁, hx₁F, rfl⟩ := Set.mem_iUnion.mp hy₁
    obtain ⟨γ₂, _, x₂, hx₂F, hEq⟩ := Set.mem_iUnion.mp hy₂
    have hval := hpair_eq hx₁F hx₂F hEq
    have hrel : (sec m₂ : G)⁻¹ * (sec m₁ : G) = (γ₂ : G)⁻¹ * (γ₁ : G) := by
      calc (sec m₂ : G)⁻¹ * (sec m₁ : G)
          = (sec m₂ : G)⁻¹ * ((sec m₁ : G) * (γ₁ : G)⁻¹) * (γ₁ : G) := by group
        _ = (sec m₂ : G)⁻¹ * ((sec m₂ : G) * (γ₂ : G)⁻¹) * (γ₁ : G) := by rw [hval]
        _ = (γ₂ : G)⁻¹ * (γ₁ : G) := by group
    have hmem_sub : (sec m₂)⁻¹ * sec m₁ ∈ Γ₁.subgroupOf Γ₂ := by
      change (sec m₂ : G)⁻¹ * (sec m₁ : G) ∈ Γ₁
      rw [hrel]
      exact mul_mem (inv_mem γ₂.2) γ₁.2
    have hq_eq : QuotientGroup.mk (s := Γ₁.subgroupOf Γ₂) (sec m₂) =
        QuotientGroup.mk (sec m₁) := QuotientGroup.eq.mpr hmem_sub
    rw [hsec m₂, hsec m₁] at hq_eq
    exact (emb.injective hq_eq).symm
  have hF₂_lt : μ F₂ < ⊤ := by
    rw [← hE_vol 0]
    exact (measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)).trans_lt hF₁_lt
  have hpos_real : 0 < (μ F₂).toReal := ENNReal.toReal_pos hF₂_ne hF₂_lt.ne
  obtain ⟨K, hK⟩ := exists_nat_gt ((μ F₁).toReal / (μ F₂).toReal)
  have hsum_le : (K : ℝ≥0∞) * μ F₂ ≤ μ F₁ := by
    calc (K : ℝ≥0∞) * μ F₂
        = ∑ m ∈ Finset.range K, μ (E m) := by
          simp_rw [hE_vol, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = μ (⋃ m ∈ Finset.range K, E m) :=
          (measure_biUnion_finset (fun m₁ _ m₂ _ h ↦ hE_disj h) (fun m _ ↦ hE_meas m)).symm
      _ ≤ μ F₁ := measure_mono (Set.iUnion₂_subset fun _ _ ↦
          Set.iUnion_subset fun _ ↦ Set.inter_subset_left)
  have htoR := ENNReal.toReal_mono hF₁_lt.ne hsum_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htoR
  have hgt : (μ F₁).toReal < (K : ℝ) * (μ F₂).toReal := (div_lt_iff₀ hpos_real).mp hK
  linarith

private theorem finite_pow_quotient {A : Type*} [CommGroup A] [hfg : Group.FG A]
    {N : ℕ} (hN : 1 ≤ N) :
    Finite (A ⧸ (powMonoidHom N : A →* A).range) := by
  classical
  obtain ⟨S_set, hS_cl, hS_fin⟩ := Group.fg_iff.mp hfg
  let S : Finset A := hS_fin.toFinset
  have hS : Subgroup.closure (S : Set A) = ⊤ := by
    simpa [S] using hS_cl
  let Q := A ⧸ (powMonoidHom N : A →* A).range
  let π : A →* Q := QuotientGroup.mk' _
  have hpowN : ∀ q : Q, q ^ N = 1 := fun q ↦ by
    induction q using QuotientGroup.induction_on with
    | H a =>
      change π (a ^ N) = 1
      exact (QuotientGroup.eq_one_iff (a ^ N)).mpr ⟨a, rfl⟩
  have hmod : ∀ (q : Q) (k : ℕ), q ^ (k % N) = q ^ k := fun q k ↦ by
    conv_rhs => rw [← Nat.div_add_mod k N]
    rw [pow_add, pow_mul, hpowN q, one_pow, one_mul]
  let φ : (S → Fin N) → Q := fun e ↦ ∏ s : S, π s.1 ^ (e s).1
  have hsurj : Function.Surjective φ := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H a =>
      have ha : a ∈ Subgroup.closure (S : Set A) := hS ▸ Subgroup.mem_top a
      refine Subgroup.closure_induction
        (p := fun x _ ↦ ∃ e : S → Fin N, φ e = π x) ?_ ?_ ?_ ?_ ha
      · intro s hs
        refine ⟨fun t ↦ if t.1 = s then ⟨1 % N, Nat.mod_lt 1 hN⟩ else ⟨0, hN⟩, ?_⟩
        dsimp [φ]
        rw [Finset.prod_eq_single ⟨s, hs⟩]
        · simp [hmod (π s) 1]
        · intro t _ hne
          have hval : t.1 ≠ s := fun h ↦ hne (Subtype.ext h)
          simp [hval]
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      · exact ⟨fun _ ↦ ⟨0, hN⟩, by simp [φ]⟩
      · rintro x y _ _ ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
        refine ⟨fun t ↦ ⟨((e₁ t).1 + (e₂ t).1) % N, Nat.mod_lt _ hN⟩, ?_⟩
        rw [map_mul, ← he₁, ← he₂]
        dsimp [φ]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun t _ ↦ by rw [hmod, pow_add]
      · rintro x _ ⟨e, he⟩
        refine ⟨fun t ↦ ⟨(N - (e t).1) % N, Nat.mod_lt _ hN⟩, ?_⟩
        rw [map_inv, ← he]
        dsimp [φ]
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [hmod]
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← pow_add, Nat.sub_add_cancel (e t).2.le, hpowN]
  exact Finite.of_surjective φ hsurj

/-! ### 2. Finite-Cusp Lifting to Single-Place `siegelSL` Factors -/

private theorem pgl_map_inj {F K : Type*} [Field F] [Field K] {N : ℕ} (hN : 1 ≤ N)
    (f : F →+* K) :
    Function.Injective (Matrix.ProjGenLinGroup.map (n := Fin N) f) := by
  refine (MonoidHom.ker_eq_bot_iff _).mp (eq_bot_iff.mpr fun x hx ↦ ?_)
  obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective x
  rw [MonoidHom.mem_ker, Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hx
  obtain ⟨c, hc⟩ := hx
  let i₀ : Fin N := ⟨0, hN⟩
  let a : F := (A : Matrix (Fin N) (Fin N) F) i₀ i₀
  have hfa : f a = c := by
    have h := congrFun (congrFun hc.symm i₀) i₀
    simpa [a] using h
  rw [Subgroup.mem_bot, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  refine ⟨a, Matrix.ext fun i j ↦ f.injective ?_⟩
  have hij := congrFun (congrFun hc.symm i) j
  by_cases h : i = j
  · subst h
    simpa [hfa] using hij.symm
  · simpa [h] using hij.symm

private theorem glMap_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {n : ℕ}
    (f : R →+* S) (g : S →+* T) (A : GL (Fin n) R) :
    Matrix.GeneralLinearGroup.map (g.comp f) A =
      Matrix.GeneralLinearGroup.map g (Matrix.GeneralLinearGroup.map f A) :=
  Units.ext (Matrix.ext fun _ _ ↦ by simp)

private theorem diag_const_smul {R : Type*} [CommRing R] {N : ℕ} (s : R) :
    Matrix.diagonal (fun _ : Fin N ↦ s) = s • (1 : Matrix (Fin N) (Fin N) R) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

private theorem valued_algebraMap {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (𝓞 F)) (x : F) :
    (Valued.v (algebraMap F (p.adicCompletion F) x) : WithZero (Multiplicative ℤ)) =
      p.valuation F x :=
  p.valuedAdicCompletion_eq_valuation' x

private theorem mem_adic_int {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (𝓞 F)) (x : p.adicCompletion F) :
    x ∈ 𝒪[p.adicCompletion F] ↔ (Valued.v x : WithZero (Multiplicative ℤ)) ≤ 1 := by
  rw [p.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring,
    HeightOneSpectrum.mem_adicCompletionIntegers]

private theorem diag_conj_entry {F₀ 𝔽 : Type*} [Field F₀] [Field 𝔽] {N r : ℕ}
    (f : F₀ →+* 𝔽) (δ : Fin r → GL (Fin N) F₀) (s : Fin r → Fin N → 𝔽ˣ)
    (θ_loc : Fin r → Matrix.SpecialLinearGroup (Fin N) 𝔽)
    (hθ : ∀ c : Fin r, (θ_loc c).1 =
      Matrix.diagonal (fun i ↦ (s c i : 𝔽)) *
        (Matrix.GeneralLinearGroup.map f (δ c) : Matrix (Fin N) (Fin N) 𝔽))
    (a b : Fin r) (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) (i j : Fin N) :
    (θ_loc b * Matrix.SpecialLinearGroup.map (f.comp (algebraMap (𝓞 F₀) F₀)) γ *
      (θ_loc a)⁻¹).1 i j =
      (s b i : 𝔽) *
        f (((δ b * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL *
          (δ a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j) *
        ((s a j)⁻¹ : 𝔽) := by
  have hθ_gl : ∀ c : Fin r, (θ_loc c).toGL =
      TauCeti.diagGL (s c) * Matrix.GeneralLinearGroup.map f (δ c) :=
    fun c ↦ Units.ext (by
      change (θ_loc c).1 = _
      rw [hθ c, Units.val_mul, TauCeti.diagGL_coe])
  have hγ_gl : (Matrix.SpecialLinearGroup.map (f.comp (algebraMap (𝓞 F₀) F₀)) γ).toGL =
      Matrix.GeneralLinearGroup.map f
        (Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL) :=
    Units.ext (Matrix.ext fun _ _ ↦ rfl)
  have hprod_gl : (θ_loc b * Matrix.SpecialLinearGroup.map (f.comp (algebraMap (𝓞 F₀) F₀)) γ *
      (θ_loc a)⁻¹).toGL =
      TauCeti.diagGL (s b) *
        Matrix.GeneralLinearGroup.map f
          (δ b * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL * (δ a)⁻¹) *
        TauCeti.diagGL (s a)⁻¹ := by
    rw [map_mul, map_mul, map_inv, hθ_gl b, hθ_gl a, mul_inv_rev, ← map_inv TauCeti.diagGL,
      hγ_gl, map_mul, map_mul, map_inv (Matrix.GeneralLinearGroup.map f) (δ a)]
    simp only [mul_assoc]
  have hval : (θ_loc b * Matrix.SpecialLinearGroup.map (f.comp (algebraMap (𝓞 F₀) F₀)) γ *
      (θ_loc a)⁻¹).1 i j =
      ((TauCeti.diagGL (s b) *
        Matrix.GeneralLinearGroup.map f
          (δ b * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL * (δ a)⁻¹) *
        TauCeti.diagGL (s a)⁻¹ : GL (Fin N) 𝔽) : Matrix (Fin N) (Fin N) 𝔽) i j := by
    change ((θ_loc b * _ * (θ_loc a)⁻¹).toGL : Matrix (Fin N) (Fin N) 𝔽) i j = _
    rw [hprod_gl]
  rw [hval, Units.val_mul, Units.val_mul, TauCeti.diagGL_coe, TauCeti.diagGL_coe,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hinv : (((s a)⁻¹ j : 𝔽ˣ) : 𝔽) = ((s a j)⁻¹ : 𝔽) := Units.val_inv_eq_inv_val (s a j)
  rw [hinv]
  rfl

private theorem global_pgl_inj {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    {S : Finset (Dynamics.NumberFieldPlace F₀)}
    (hS : ∀ w : InfinitePlace F₀, (Sum.inl w : Dynamics.NumberFieldPlace F₀) ∈ S) :
    Function.Injective (Dynamics.globalToSArithmeticPGLHom N F₀ S) := by
  intro x y hxy
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F₀))
  exact pgl_map_inj hN (algebraMap F₀ w₀.Completion) (congrFun hxy ⟨.inl w₀, hS w₀⟩)

private def sArithSplit {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    {S_inf S' : Finset (Dynamics.NumberFieldPlace F₀)}
    {T_fin : Finset (HeightOneSpectrum (𝓞 F₀))}
    (hS_inf : ∀ w : InfinitePlace F₀, (Sum.inl w : Dynamics.NumberFieldPlace F₀) ∈ S_inf)
    (hno_fin : ∀ p : HeightOneSpectrum (𝓞 F₀),
      (Sum.inr p : Dynamics.NumberFieldPlace F₀) ∉ S_inf)
    (hSS' : S_inf ⊆ S')
    (hTS' : ∀ p ∈ T_fin, (Sum.inr p : Dynamics.NumberFieldPlace F₀) ∈ S')
    (hSf' : Dynamics.finitePlacesFinset S' = T_fin) :
    Dynamics.SArithmeticPGL N F₀ S' ≃*
      Dynamics.SArithmeticPGL N F₀ S_inf × (∀ p : T_fin, PGL(N, p.1.adicCompletion F₀)) where
  toFun g := (fun v : S_inf ↦ g ⟨v.1, hSS' v.2⟩, fun p : T_fin ↦ g ⟨.inr p.1, hTS' p.1 p.2⟩)
  invFun pair u :=
    match hu : u.1 with
    | .inl w => pair.1 ⟨.inl w, hS_inf w⟩
    | .inr p => pair.2 ⟨p, hSf' ▸ Dynamics.mem_finitePlacesFinset.mpr (hu ▸ u.2)⟩
  left_inv g := by
    funext ⟨u, hu⟩
    cases u with
    | inl _ => rfl
    | inr _ => rfl
  right_inv := fun ⟨g₁, g₂⟩ ↦ by
    refine Prod.ext (funext fun ⟨v, hv⟩ ↦ ?_) (funext fun _ ↦ rfl)
    cases v with
    | inl _ => rfl
    | inr p => exact (hno_fin p hv).elim
  map_mul' _ _ := rfl

private theorem cont_sArithSplit {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    {S_inf S' : Finset (Dynamics.NumberFieldPlace F₀)}
    {T_fin : Finset (HeightOneSpectrum (𝓞 F₀))}
    (hS_inf : ∀ w : InfinitePlace F₀, (Sum.inl w : Dynamics.NumberFieldPlace F₀) ∈ S_inf)
    (hno_fin : ∀ p : HeightOneSpectrum (𝓞 F₀),
      (Sum.inr p : Dynamics.NumberFieldPlace F₀) ∉ S_inf)
    (hSS' : S_inf ⊆ S')
    (hTS' : ∀ p ∈ T_fin, (Sum.inr p : Dynamics.NumberFieldPlace F₀) ∈ S')
    (hSf' : Dynamics.finitePlacesFinset S' = T_fin) :
    Continuous (sArithSplit (N := N) hS_inf hno_fin hSS' hTS' hSf') :=
  Continuous.prodMk
    (continuous_pi fun v : S_inf ↦
      continuous_apply (A := fun u : S' ↦ PGL(N, Dynamics.NumberFieldCompletion F₀ u.1))
        ⟨v.1, hSS' v.2⟩)
    (continuous_pi fun p : T_fin ↦
      continuous_apply (A := fun u : S' ↦ PGL(N, Dynamics.NumberFieldCompletion F₀ u.1))
        ⟨.inr p.1, hTS' p.1 p.2⟩)

private theorem cont_sArithSplit_symm {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    {S_inf S' : Finset (Dynamics.NumberFieldPlace F₀)}
    {T_fin : Finset (HeightOneSpectrum (𝓞 F₀))}
    (hS_inf : ∀ w : InfinitePlace F₀, (Sum.inl w : Dynamics.NumberFieldPlace F₀) ∈ S_inf)
    (hno_fin : ∀ p : HeightOneSpectrum (𝓞 F₀),
      (Sum.inr p : Dynamics.NumberFieldPlace F₀) ∉ S_inf)
    (hSS' : S_inf ⊆ S')
    (hTS' : ∀ p ∈ T_fin, (Sum.inr p : Dynamics.NumberFieldPlace F₀) ∈ S')
    (hSf' : Dynamics.finitePlacesFinset S' = T_fin) :
    Continuous (sArithSplit (N := N) hS_inf hno_fin hSS' hTS' hSf').symm := by
  refine continuous_pi fun ⟨u, hu⟩ ↦ ?_
  cases u with
  | inl w =>
    exact (continuous_apply
      (A := fun v : S_inf ↦ PGL(N, Dynamics.NumberFieldCompletion F₀ v.1))
      ⟨.inl w, hS_inf w⟩).comp continuous_fst
  | inr p =>
    exact (continuous_apply
      (A := fun q : T_fin ↦ PGL(N, q.1.adicCompletion F₀))
      ⟨p, hSf' ▸ Dynamics.mem_finitePlacesFinset.mpr hu⟩).comp continuous_snd

private theorem discrete_proj_compact {G H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    {Λ : Subgroup (G × H)} [DiscreteTopology Λ]
    {U : Subgroup H} (hU_comp : IsCompact (U : Set H))
    (hinj : ∀ h ∈ U, ((1 : G), h) ∈ Λ → h = 1) :
    DiscreteTopology (Dynamics.projSubgroupOfCompactOpen Λ U) := by
  have hΛ_cl : IsClosed (Λ : Set (G × H)) := Subgroup.isClosed_of_discreteTopology
  obtain ⟨W, hW_open, hW_pre⟩ := isOpen_induced_iff.mp (isOpen_discrete ({(1 : Λ)} : Set Λ))
  have hdiff : (Λ : Set (G × H)) \ {(1 : G × H)} = (Λ : Set (G × H)) ∩ Wᶜ := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff]
    refine ⟨fun ⟨hzΛ, hzne⟩ ↦ ⟨hzΛ, fun hzW ↦ hzne ?_⟩,
      fun ⟨hzΛ, hzW⟩ ↦ ⟨hzΛ, fun hz1 ↦ hzW ?_⟩⟩
    · have hm : (⟨z, hzΛ⟩ : Λ) ∈ Subtype.val ⁻¹' W := hzW
      rw [hW_pre, Set.mem_singleton_iff] at hm
      exact congrArg Subtype.val hm
    · have h1W : (1 : Λ) ∈ Subtype.val ⁻¹' W := by
        rw [hW_pre]
        exact Set.mem_singleton 1
      exact hz1.symm ▸ h1W
  have hO_open : IsOpen (((Λ : Set (G × H)) \ {(1 : G × H)})ᶜ) := by
    rw [hdiff]
    exact (hΛ_cl.inter hW_open.isClosed_compl).isOpen_compl
  have hsub : ({(1 : G)} : Set G) ×ˢ (U : Set H) ⊆
      ((Λ : Set (G × H)) \ {(1 : G × H)})ᶜ := by
    rintro ⟨g, h⟩ ⟨rfl, hh⟩ ⟨hghΛ, hghne⟩
    exact hghne (Prod.ext rfl (hinj h hh hghΛ))
  obtain ⟨V_G, _, hVG_open, _, h1VG, hVH_sub, hprod_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hU_comp hO_open hsub
  refine discreteTopology_of_isOpen_singleton_one ?_
  have hpre : (Subtype.val : Dynamics.projSubgroupOfCompactOpen Λ U → G) ⁻¹' V_G = {1} := by
    ext ⟨g, h, hhU, hghΛ⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
    refine ⟨fun hgV ↦ ?_, fun hg1 ↦ hg1 ▸ h1VG (Set.mem_singleton 1)⟩
    by_contra hg1
    exact hprod_sub ⟨hgV, hVH_sub hhU⟩ ⟨hghΛ, fun hp ↦ hg1 (congrArg Prod.fst hp)⟩
  rw [← hpre]
  exact hVG_open.preimage continuous_subtype_val

private def realSign (P : Prop) [Decidable P] : ℝ :=
  if P then -1 else 1

private theorem realSign_sq (P : Prop) [Decidable P] :
    realSign P * realSign P = 1 := by
  unfold realSign
  split_ifs
  · norm_num
  · norm_num

private theorem realSign_abs (P : Prop) [Decidable P] :
    |realSign P| = 1 := by
  unfold realSign
  split_ifs
  · norm_num
  · norm_num

private theorem realSign_ne_zero (P : Prop) [Decidable P] :
    realSign P ≠ 0 := by
  intro h0
  have h1 := realSign_abs P
  rw [h0, abs_zero] at h1
  exact zero_ne_one h1

private theorem exists_pgl_cusps (F₀ : Type*) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (S_inf : Finset (Dynamics.NumberFieldPlace F₀))
    (hS_inf : ∀ w : InfinitePlace F₀, (Sum.inl w : Dynamics.NumberFieldPlace F₀) ∈ S_inf)
    (hno_fin : ∀ p : HeightOneSpectrum (𝓞 F₀),
      (Sum.inr p : Dynamics.NumberFieldPlace F₀) ∉ S_inf) :
    ∃ (r₀ : ℕ) (c₁ M₁ : ℝ) (δ₀ : Fin r₀ → GL (Fin N) F₀),
      0 < c₁ ∧ 0 ≤ M₁ ∧
      ∀ x_inf : Dynamics.SArithmeticPGL N F₀ S_inf,
        ∃ (A₀ : GL (Fin N) (𝓞 F₀)) (b₀ : Fin r₀),
          ∀ w : InfinitePlace F₀,
            (Dynamics.globalToSArithmeticPGLHom N F₀ S_inf
                (Matrix.ProjGenLinGroup.mk
                  (δ₀ b₀ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) A₀)) * x_inf)
              ⟨.inl w, hS_inf w⟩ ∈
            Dynamics.siegelSetPGLInfinitePlace w N c₁ M₁ := by
  classical
  let inrPlace : HeightOneSpectrum (𝓞 F₀) → Dynamics.NumberFieldPlace F₀ := Sum.inr
  have hfin_empty : Dynamics.finitePlacesOf (S_inf : Set (Dynamics.NumberFieldPlace F₀)) = ∅ :=
    Set.eq_empty_of_forall_notMem fun p hp ↦ hno_fin p hp
  obtain ⟨T_fin, _, hPID_T⟩ :=
    IsDedekindDomain.exists_finset_superset_isPrincipalIdealRing_integer (R := 𝓞 F₀) F₀ ∅
  let S' : Finset (Dynamics.NumberFieldPlace F₀) := S_inf ∪ T_fin.image inrPlace
  have hSS' : S_inf ⊆ S' := Finset.subset_union_left
  have hS' : ∀ w : InfinitePlace F₀, (Sum.inl w : Dynamics.NumberFieldPlace F₀) ∈ S' :=
    fun w ↦ hSS' (hS_inf w)
  have hSf' : Dynamics.finitePlacesFinset S' = T_fin := by
    ext p
    rw [Dynamics.mem_finitePlacesFinset]
    change inrPlace p ∈ S_inf ∪ T_fin.image inrPlace ↔ p ∈ T_fin
    rw [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (hpS | ⟨q, hq, hqp⟩)
      · exact (hno_fin p hpS).elim
      · exact Sum.inr.inj hqp ▸ hq
    · exact fun hp ↦ Or.inr ⟨p, hp, rfl⟩
  have hfinOf_S' : Dynamics.finitePlacesOf (S' : Set (Dynamics.NumberFieldPlace F₀)) =
      (T_fin : Set (HeightOneSpectrum (𝓞 F₀))) := by
    rw [← Dynamics.coe_finitePlacesFinset, hSf']
  have _ : IsPrincipalIdealRing
      ((Dynamics.finitePlacesOf (S' : Set (Dynamics.NumberFieldPlace F₀))).integer F₀) := by
    rw [hfinOf_S']
    exact hPID_T
  let G_inf := Dynamics.SArithmeticPGL N F₀ S_inf
  let H := ∀ p : T_fin, PGL(N, p.1.adicCompletion F₀)
  have hTS' : ∀ p ∈ T_fin, (Sum.inr p : Dynamics.NumberFieldPlace F₀) ∈ S' :=
    fun p hp ↦ Finset.mem_union_right S_inf (Finset.mem_image_of_mem inrPlace hp)
  let splitHom := sArithSplit (N := N) hS_inf hno_fin hSS' hTS' hSf'
  have hsplit_cont : Continuous splitHom :=
    cont_sArithSplit hS_inf hno_fin hSS' hTS' hSf'
  have hsplit_symm_cont : Continuous splitHom.symm :=
    cont_sArithSplit_symm hS_inf hno_fin hSS' hTS' hSf'
  let K_H : Subgroup H :=
    Subgroup.pi Set.univ fun p : T_fin ↦ Dynamics.pglCompactOpenSubgroup (p.1.adicCompletion F₀) N
  have hKH_open : IsOpen (K_H : Set H) := by
    change IsOpen (Set.univ.pi fun p : T_fin ↦
      (Dynamics.pglCompactOpenSubgroup (p.1.adicCompletion F₀) N :
        Set PGL(N, p.1.adicCompletion F₀)))
    refine isOpen_set_pi Set.finite_univ fun p _ ↦ ?_
    have _ : Finite (𝓞 F₀ ⧸ p.1.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.1.ne_bot
    have _ : LocallyCompactSpace (p.1.adicCompletion F₀) :=
      Dynamics.instLocallyCompactSpaceNumberFieldCompletion F₀ (.inr p.1)
    have _ : IsNonarchimedeanLocalField (p.1.adicCompletion F₀) := ⟨⟩
    exact Dynamics.isOpen_pglCompactOpenSubgroup (p.1.adicCompletion F₀) N
  have hKH_comp : IsCompact (K_H : Set H) := by
    change IsCompact (Set.univ.pi fun p : T_fin ↦
      (Dynamics.pglCompactOpenSubgroup (p.1.adicCompletion F₀) N :
        Set PGL(N, p.1.adicCompletion F₀)))
    refine isCompact_univ_pi fun p ↦ ?_
    have _ : Finite (𝓞 F₀ ⧸ p.1.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.1.ne_bot
    have _ : LocallyCompactSpace (p.1.adicCompletion F₀) :=
      Dynamics.instLocallyCompactSpaceNumberFieldCompletion F₀ (.inr p.1)
    have _ : IsNonarchimedeanLocalField (p.1.adicCompletion F₀) := ⟨⟩
    exact Dynamics.isCompact_pglCompactOpenSubgroup (p.1.adicCompletion F₀) N
  let Λ : Subgroup (G_inf × H) :=
    (Dynamics.sIntegralPGLSubgroup N F₀ S').map splitHom.toMonoidHom
  have _ : DiscreteTopology (Dynamics.sIntegralPGLSubgroup N F₀ S') :=
    Dynamics.discreteTopology_sIntegralPGLSubgroup F₀ S' hS'
  have _ : DiscreteTopology Λ := by
    have hinv_mem (y : Λ) : splitHom.symm y.1 ∈ Dynamics.sIntegralPGLSubgroup N F₀ S' := by
      rcases y.2 with ⟨x, hx, hxy⟩
      have hxe : splitHom.symm y.1 = x := by
        rw [← hxy]
        exact splitHom.symm_apply_apply x
      rwa [hxe]
    let eΛ : Dynamics.sIntegralPGLSubgroup N F₀ S' ≃ₜ Λ :=
      { toFun := fun x ↦ ⟨splitHom x.1, x.1, x.2, rfl⟩
        invFun := fun y ↦ ⟨splitHom.symm y.1, hinv_mem y⟩
        left_inv := fun x ↦ Subtype.ext (splitHom.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (splitHom.apply_symm_apply y.1)
        continuous_toFun :=
          (hsplit_cont.comp continuous_subtype_val).subtype_mk fun x ↦ ⟨x.1, x.2, rfl⟩
        continuous_invFun := (hsplit_symm_cont.comp continuous_subtype_val).subtype_mk hinv_mem }
    exact eΛ.symm.isEmbedding.discreteTopology
  have hinj_Λ : ∀ h ∈ K_H, ((1 : G_inf), h) ∈ Λ → h = 1 := by
    rintro h _ ⟨g', ⟨γ', rfl⟩, hsg⟩
    have hfst : (splitHom (Dynamics.sIntegralPGLToSArithmeticHom N F₀ S' γ')).1 = 1 :=
      congrArg Prod.fst hsg
    let xF : PGL(N, F₀) := Matrix.ProjGenLinGroup.map
      ((Dynamics.finitePlacesOf (S' : Set (Dynamics.NumberFieldPlace F₀))).integer F₀).subtype γ'
    have hxS : Dynamics.globalToSArithmeticPGLHom N F₀ S_inf xF = 1 := hfst
    have hxF1 : xF = 1 := global_pgl_inj hN hS_inf (hxS.trans (map_one _).symm)
    have hsnd : (splitHom (Dynamics.sIntegralPGLToSArithmeticHom N F₀ S' γ')).2 = h :=
      congrArg Prod.snd hsg
    rw [← hsnd]
    funext p
    change Matrix.ProjGenLinGroup.map (algebraMap F₀ (p.1.adicCompletion F₀)) xF = 1
    rw [hxF1, map_one]
  let Γ₀ : Subgroup G_inf := Dynamics.projSubgroupOfCompactOpen Λ K_H
  have _ : DiscreteTopology Γ₀ := discrete_proj_compact hKH_comp hinj_Λ
  let Γ_int := Dynamics.sIntegralPGLSubgroup N F₀ S_inf
  let R_S := (Dynamics.finitePlacesOf (S_inf : Set (Dynamics.NumberFieldPlace F₀))).integer F₀
  let R_S' := (Dynamics.finitePlacesOf (S' : Set (Dynamics.NumberFieldPlace F₀))).integer F₀
  have hle_Γ₀ : Γ_int ≤ Γ₀ := by
    rintro g ⟨γ, rfl⟩
    let inclSub : R_S →+* R_S' :=
      { toFun := fun x ↦ ⟨x.1, fun p hp ↦ x.2 p fun hp_inf ↦ hp (hSS' hp_inf)⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    let γ' : PGL(N, R_S') := Matrix.ProjGenLinGroup.map inclSub γ
    refine ⟨(splitHom (Dynamics.sIntegralPGLToSArithmeticHom N F₀ S' γ')).2, ?_,
      Dynamics.sIntegralPGLToSArithmeticHom N F₀ S' γ', ⟨γ', rfl⟩, ?_⟩
    · intro p _
      obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
      have hpS : p.1 ∉ Dynamics.finitePlacesOf (S_inf : Set (Dynamics.NumberFieldPlace F₀)) :=
        hfin_empty ▸ Set.notMem_empty p.1
      let B_p : GL (Fin N) (p.1.adicCompletion F₀) :=
        Matrix.GeneralLinearGroup.map ((algebraMap F₀ (p.1.adicCompletion F₀)).comp R_S.subtype) A
      refine ⟨B_p, ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, ?_⟩
      · rw [mem_adic_int, Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply,
          RingHom.comp_apply, valued_algebraMap]
        exact ((A : Matrix (Fin N) (Fin N) R_S) i j).2 p.1 hpS
      · rw [mem_adic_int, ← map_inv, Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply,
          RingHom.comp_apply, valued_algebraMap]
        exact (((A⁻¹ : GL (Fin N) R_S) : Matrix (Fin N) (Fin N) R_S) i j).2 p.1 hpS
      · change Matrix.ProjGenLinGroup.mk B_p =
          Matrix.ProjGenLinGroup.map (algebraMap F₀ (p.1.adicCompletion F₀))
            (Matrix.ProjGenLinGroup.map R_S'.subtype
              (Matrix.ProjGenLinGroup.map inclSub (Matrix.ProjGenLinGroup.mk A)))
        rw [Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.map_mk,
          Matrix.ProjGenLinGroup.map_mk]
        dsimp only [B_p]
        rw [glMap_comp, ← glMap_comp inclSub R_S'.subtype]
        rfl
    · refine Prod.ext (funext fun v ↦ ?_) rfl
      obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
      change Matrix.ProjGenLinGroup.map (Dynamics.toNumberFieldCompletion F₀ v.1)
          (Matrix.ProjGenLinGroup.map R_S'.subtype (Matrix.ProjGenLinGroup.map inclSub
            (Matrix.ProjGenLinGroup.mk A))) =
        Matrix.ProjGenLinGroup.map (Dynamics.toNumberFieldCompletion F₀ v.1)
          (Matrix.ProjGenLinGroup.map R_S.subtype (Matrix.ProjGenLinGroup.mk A))
      rw [Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.map_mk,
        Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.map_mk,
        Matrix.ProjGenLinGroup.map_mk, ← glMap_comp inclSub R_S'.subtype]
      rfl
  let _ : MeasurableSpace G_inf := borel _
  have _ : BorelSpace G_inf := ⟨rfl⟩
  let μ_inf : Measure G_inf := Measure.haar
  have hlat_int : Γ_int.IsMeasureLattice μ_inf :=
    Dynamics.isMeasureLattice_sIntegralPGLSubgroup hN F₀ S_inf hS_inf μ_inf
  have _ : Finite (Γ₀ ⧸ Γ_int.subgroupOf Γ₀) :=
    finite_quotient_lattice μ_inf hle_Γ₀ hlat_int
  let _ : Fintype (Γ₀ ⧸ Γ_int.subgroupOf Γ₀) := Fintype.ofFinite _
  obtain ⟨c₁, M₁, R_u, hc₁, hM₁, _, hcov_S'⟩ :=
    Dynamics.exists_sArithmeticSiegel_cover_of_isPrincipalIdealRing hN F₀ S' hS'
  let Ω_fin : Set H := (Set.univ.pi fun p : T_fin ↦ Dynamics.nonarchSiegelPGL p.1 N R_u)⁻¹
  have hΩ_comp : IsCompact Ω_fin :=
    (isCompact_univ_pi fun p : T_fin ↦ Dynamics.isCompact_nonarchSiegelPGL p.1 N R_u).inv
  have hopen_coset : ∀ y : H, IsOpen ((K_H : Set H) * {y}) := fun y ↦ by
    have hEq : (K_H : Set H) * {y} = (fun z : H ↦ z * y⁻¹) ⁻¹' (K_H : Set H) := by
      ext z
      constructor
      · rintro ⟨k, hk, y', hy', hky⟩
        rw [Set.mem_singleton_iff] at hy'
        rw [hy'] at hky
        rw [← hky]
        change k * y * y⁻¹ ∈ K_H
        rwa [mul_inv_cancel_right]
      · intro hz
        exact ⟨z * y⁻¹, hz, y, rfl, inv_mul_cancel_right z y⟩
    rw [hEq]
    exact hKH_open.preimage (continuous_id.mul continuous_const)
  obtain ⟨Y_fin, hY_cov⟩ := hΩ_comp.elim_finite_subcover (fun y : H ↦ (K_H : Set H) * {y})
    hopen_coset (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, ⟨1, one_mem K_H, y, rfl, one_mul y⟩⟩)
  let finProj (γ' : PGL(N, R_S')) : H :=
    (splitHom (Dynamics.sIntegralPGLToSArithmeticHom N F₀ S' γ')).2
  let Y_hit : Finset H :=
    Y_fin.filter fun y ↦ ∃ γ' : PGL(N, R_S'), finProj γ' ∈ (K_H : Set H) * {y}
  choose η_wit hη_wit using fun y : Y_hit ↦ (Finset.mem_filter.mp y.2).2
  let Q_cos := Γ₀ ⧸ Γ_int.subgroupOf Γ₀
  let qOut (q : Q_cos) : Γ₀ := Quotient.out q
  choose _ _ hΛ_qOut using fun q : Q_cos ↦ (qOut q).2
  choose _ hγ'_qOut hsg_qOut using fun q : Q_cos ↦ hΛ_qOut q
  choose γ'_qOut hγ'_eq using fun q : Q_cos ↦ hγ'_qOut q
  let Idx₀ := Q_cos × Y_hit
  let eIdx₀ : Fin (Fintype.card Idx₀) ≃ Idx₀ := (Fintype.equivFin Idx₀).symm
  choose A_qOut hA_qOut using fun q : Q_cos ↦ Matrix.ProjGenLinGroup.mk_surjective (γ'_qOut q)
  choose A_η hA_η using fun y : Y_hit ↦ Matrix.ProjGenLinGroup.mk_surjective (η_wit y)
  let δ₀ : Fin (Fintype.card Idx₀) → GL (Fin N) F₀ := fun b ↦
    let p := eIdx₀ b
    (Matrix.GeneralLinearGroup.map R_S'.subtype (A_η p.2))⁻¹ *
      Matrix.GeneralLinearGroup.map R_S'.subtype (A_qOut p.1)
  refine ⟨Fintype.card Idx₀, c₁, M₁, δ₀, hc₁, hM₁, fun x_inf ↦ ?_⟩
  have hmem_univ : splitHom.symm (x_inf, 1) ∈
      (Dynamics.sIntegralPGLSubgroup N F₀ S' : Set _) *
        Dynamics.sArithmeticSiegelSet F₀ S' N c₁ M₁ R_u :=
    hcov_S' ▸ Set.mem_univ _
  rcases hmem_univ with ⟨g_int, ⟨γ', rfl⟩, ω, hω, hprod_eq⟩
  have hsplit_eq := congrArg splitHom hprod_eq
  rw [map_mul, splitHom.apply_symm_apply] at hsplit_eq
  have hfst_eq : (splitHom (Dynamics.sIntegralPGLToSArithmeticHom N F₀ S' γ')).1 * (splitHom ω).1 =
      x_inf := congrArg Prod.fst hsplit_eq
  have hsnd_eq : finProj γ' * (splitHom ω).2 = 1 := congrArg Prod.snd hsplit_eq
  have hfin_in_Ω : finProj γ' ∈ Ω_fin := by
    rw [Set.mem_inv]
    have hω_eq : (finProj γ')⁻¹ = (splitHom ω).2 := inv_eq_of_mul_eq_one_right hsnd_eq
    rw [hω_eq]
    intro p _
    exact (Dynamics.mem_sArithmeticSiegelSet_iff.mp hω) ⟨.inr p.1, hTS' p.1 p.2⟩
  obtain ⟨y_cos, hy_in, hfin_cos⟩ := Set.mem_iUnion₂.mp (hY_cov hfin_in_Ω)
  have hy_hit : y_cos ∈ Y_hit := Finset.mem_filter.mpr ⟨hy_in, γ', hfin_cos⟩
  let ySub : Y_hit := ⟨y_cos, hy_hit⟩
  rcases hfin_cos with ⟨k₁, hk₁, y₁, hy₁, hk₁_eq⟩
  rw [Set.mem_singleton_iff] at hy₁
  subst hy₁
  rcases hη_wit ySub with ⟨k₂, hk₂, y₂, hy₂, hk₂_eq⟩
  rw [Set.mem_singleton_iff] at hy₂
  subst hy₂
  have hk_mem : finProj (γ' * (η_wit ySub)⁻¹) ∈ K_H := by
    have hmap : finProj (γ' * (η_wit ySub)⁻¹) = finProj γ' * (finProj (η_wit ySub))⁻¹ := by
      dsimp [finProj]
      rw [map_mul, map_inv, map_mul, map_inv]
      rfl
    rw [hmap, ← hk₁_eq, ← hk₂_eq]
    have hsimp : (k₁ * (ySub : H)) * (k₂ * (ySub : H))⁻¹ = k₁ * k₂⁻¹ := by group
    rw [hsimp]
    exact mul_mem hk₁ (inv_mem hk₂)
  let g₀_inf : Γ₀ := ⟨(splitHom (Dynamics.sIntegralPGLToSArithmeticHom N F₀ S'
      (γ' * (η_wit ySub)⁻¹))).1,
    finProj (γ' * (η_wit ySub)⁻¹), hk_mem,
    Dynamics.sIntegralPGLToSArithmeticHom N F₀ S' (γ' * (η_wit ySub)⁻¹),
    ⟨γ' * (η_wit ySub)⁻¹, rfl⟩, rfl⟩
  let q : Q_cos := QuotientGroup.mk g₀_inf⁻¹
  have hq_rel : g₀_inf * qOut q ∈ Γ_int.subgroupOf Γ₀ := by
    have h1 : QuotientGroup.mk (s := Γ_int.subgroupOf Γ₀) g₀_inf⁻¹ =
        QuotientGroup.mk (qOut q) := (Quotient.out_eq q).symm
    have h2 := QuotientGroup.eq.mp h1
    simpa only [inv_inv] using h2
  obtain ⟨γ_pgl_S, hγ_pgl_S⟩ :=
    (Subgroup.mem_subgroupOf.mp hq_rel : (g₀_inf * qOut q : G_inf) ∈ _)
  let ringEqEmpty : R_S ≃+* 𝓞 F₀ :=
    ((Subalgebra.equivOfEq _ _
      ((congrArg (fun S : Set (HeightOneSpectrum (𝓞 F₀)) ↦ S.integer F₀) hfin_empty).trans
        (IsDedekindDomain.integer_empty (𝓞 F₀) F₀))).trans
      (Algebra.botEquivOfInjective (IsFractionRing.injective (𝓞 F₀) F₀))).toRingEquiv
  have hringEq_coe : ∀ z : R_S,
      algebraMap (𝓞 F₀) F₀ (ringEqEmpty z) = (z : F₀) := fun z ↦ by
    simp [ringEqEmpty, Algebra.algebraMap_botEquivOfInjective]
  obtain ⟨A_int0, hA_int0⟩ := Matrix.ProjGenLinGroup.mk_surjective
    (Matrix.ProjGenLinGroup.map (ringEqEmpty : R_S →+* 𝓞 F₀) γ_pgl_S)
  let b₀ : Fin (Fintype.card Idx₀) := eIdx₀.symm (q, ySub)
  have hA_pgl : Matrix.ProjGenLinGroup.mk
      (Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) A_int0) =
      Matrix.ProjGenLinGroup.map R_S'.subtype (γ' * (η_wit ySub)⁻¹) *
        Matrix.ProjGenLinGroup.map R_S'.subtype (γ'_qOut q) := by
    apply global_pgl_inj hN hS_inf
    have hlhs : Dynamics.globalToSArithmeticPGLHom N F₀ S_inf
        (Matrix.ProjGenLinGroup.mk
          (Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) A_int0)) =
        (g₀_inf : G_inf) * (qOut q : G_inf) := by
      rw [← Subgroup.coe_mul, ← hγ_pgl_S]
      funext v
      have hmk0 : Matrix.ProjGenLinGroup.mk A_int0 =
          Matrix.ProjGenLinGroup.map (ringEqEmpty : R_S →+* 𝓞 F₀) γ_pgl_S := hA_int0
      obtain ⟨B₀, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective γ_pgl_S
      have hsub_eq : Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀)
          (Matrix.GeneralLinearGroup.map (ringEqEmpty : R_S →+* 𝓞 F₀) B₀) =
          Matrix.GeneralLinearGroup.map R_S.subtype B₀ := by
        ext i j
        exact hringEq_coe ((B₀ : Matrix _ _ _) i j)
      change Matrix.ProjGenLinGroup.map _
          (Matrix.ProjGenLinGroup.map (algebraMap (𝓞 F₀) F₀)
            (Matrix.ProjGenLinGroup.mk A_int0)) =
        Matrix.ProjGenLinGroup.map _
          (Matrix.ProjGenLinGroup.map _ (Matrix.ProjGenLinGroup.mk B₀))
      rw [hmk0, Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.map_mk, hsub_eq,
        ← Matrix.ProjGenLinGroup.map_mk]
    rw [hlhs, map_mul]
    congr 1
    have hf_q : (splitHom (Dynamics.sIntegralPGLToSArithmeticHom N F₀ S' (γ'_qOut q))).1 =
        (qOut q : G_inf) := by
      rw [hγ'_eq q]
      exact congrArg Prod.fst (hsg_qOut q)
    rw [← hf_q]
    rfl
  have hpgl_prod : Matrix.ProjGenLinGroup.mk
      (δ₀ b₀ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) A_int0⁻¹) =
      (Matrix.ProjGenLinGroup.map R_S'.subtype γ')⁻¹ := by
    have hδ₀_eq : δ₀ b₀ =
        (Matrix.GeneralLinearGroup.map R_S'.subtype (A_η ySub))⁻¹ *
          Matrix.GeneralLinearGroup.map R_S'.subtype (A_qOut q) := by
      dsimp [δ₀, b₀]
      rw [eIdx₀.apply_symm_apply]
    rw [map_mul, map_inv, map_inv, hδ₀_eq, hA_pgl,
      map_mul, map_inv, ← Matrix.ProjGenLinGroup.map_mk, hA_η ySub,
      ← Matrix.ProjGenLinGroup.map_mk, hA_qOut q, map_mul, map_inv]
    group
  have hpgl_id : Dynamics.globalToSArithmeticPGLHom N F₀ S_inf
      (Matrix.ProjGenLinGroup.mk
        (δ₀ b₀ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) A_int0⁻¹)) * x_inf =
      (splitHom ω).1 := by
    rw [hpgl_prod, map_inv, ← hfst_eq]
    exact inv_mul_cancel_left _ _
  refine ⟨A_int0⁻¹, b₀, fun w ↦ ?_⟩
  have hw_eval := congrFun hpgl_id ⟨.inl w, hS_inf w⟩
  rw [hw_eval]
  exact (Dynamics.mem_sArithmeticSiegelSet_iff.mp hω) ⟨.inl w, hS' w⟩

private theorem exists_sl_cusps (F₀ : Type*) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (S_inf : Finset (Dynamics.NumberFieldPlace F₀))
    (hS_inf : ∀ w : InfinitePlace F₀, (Sum.inl w : Dynamics.NumberFieldPlace F₀) ∈ S_inf)
    (hno_fin : ∀ p : HeightOneSpectrum (𝓞 F₀),
      (Sum.inr p : Dynamics.NumberFieldPlace F₀) ∉ S_inf) :
    ∃ (r : ℕ) (c₁ M₁ : ℝ) (δ : Fin r → GL (Fin N) F₀),
      0 < c₁ ∧ 0 ≤ M₁ ∧
      ∀ x_inf : Dynamics.SArithmeticPGL N F₀ S_inf,
        ∃ (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) (a : Fin r),
          ∀ w : InfinitePlace F₀,
            (Dynamics.globalToSArithmeticPGLHom N F₀ S_inf
                (Matrix.ProjGenLinGroup.mk
                  (δ a * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL)) *
                x_inf)
              ⟨.inl w, hS_inf w⟩ ∈
            Dynamics.siegelSetPGLInfinitePlace w N c₁ M₁ := by
  classical
  obtain ⟨r₀, c₁, M₁, δ₀, hc₁, hM₁, hcov₀⟩ := exists_pgl_cusps F₀ hN S_inf hS_inf hno_fin
  have _ : Group.FG (𝓞 F₀)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  have _ : Finite ((𝓞 F₀)ˣ ⧸ (powMonoidHom N : (𝓞 F₀)ˣ →* (𝓞 F₀)ˣ).range) :=
    finite_pow_quotient hN
  let Q_unit := (𝓞 F₀)ˣ ⧸ (powMonoidHom N : (𝓞 F₀)ˣ →* (𝓞 F₀)ˣ).range
  let _ : Fintype Q_unit := Fintype.ofFinite _
  let uOut (u : Q_unit) : (𝓞 F₀)ˣ := Quotient.out u
  let diagUnit (v : (𝓞 F₀)ˣ) : GL (Fin N) (𝓞 F₀) :=
    TauCeti.diagGL (fun i : Fin N ↦ if i.1 = 0 then v else 1)
  have hdet_diagUnit (v : (𝓞 F₀)ˣ) :
      (diagUnit v : Matrix (Fin N) (Fin N) (𝓞 F₀)).det = (v : 𝓞 F₀) := by
    let i₀ : Fin N := ⟨0, hN⟩
    rw [TauCeti.diagGL_coe, Matrix.det_diagonal,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest : (∏ i ∈ Finset.univ.erase i₀,
        ((if i.1 = 0 then v else 1 : (𝓞 F₀)ˣ) : 𝓞 F₀)) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hne : i.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
      simp [hne]
    simp [i₀, hrest]
  let Idx := Fin r₀ × Q_unit
  let eIdx : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  let δ : Fin (Fintype.card Idx) → GL (Fin N) F₀ := fun a ↦
    let p := eIdx a
    δ₀ p.1 * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) (diagUnit (uOut p.2))⁻¹
  refine ⟨Fintype.card Idx, c₁, M₁, δ, hc₁, hM₁, fun x_inf ↦ ?_⟩
  obtain ⟨A₀, b₀, hw₀⟩ := hcov₀ x_inf
  let det_u0 : (𝓞 F₀)ˣ := Units.map Matrix.detMonoidHom A₀
  let u_cls : Q_unit := QuotientGroup.mk det_u0⁻¹
  have hu_rel : (uOut u_cls)⁻¹ * det_u0⁻¹ ∈ (powMonoidHom N : (𝓞 F₀)ˣ →* (𝓞 F₀)ˣ).range :=
    QuotientGroup.eq.mp (Quotient.out_eq u_cls)
  obtain ⟨v₀, hv₀⟩ := hu_rel
  change v₀ ^ N = (uOut u_cls)⁻¹ * det_u0⁻¹ at hv₀
  let A_sl : GL (Fin N) (𝓞 F₀) :=
    diagUnit (uOut u_cls) * A₀ * Matrix.GeneralLinearGroup.scalar (Fin N) v₀
  have hdet_sl : (A_sl : Matrix (Fin N) (Fin N) (𝓞 F₀)).det = 1 := by
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, hdet_diagUnit,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.det_diagonal,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hdet_A0 : (A₀ : Matrix (Fin N) (Fin N) (𝓞 F₀)).det = (det_u0 : 𝓞 F₀) := rfl
    rw [hdet_A0]
    have hgrp : uOut u_cls * det_u0 * v₀ ^ N = 1 := by
      rw [hv₀, mul_comm (uOut u_cls) det_u0, ← mul_inv_rev, mul_inv_cancel]
    have hval := congrArg (Units.val : (𝓞 F₀)ˣ → 𝓞 F₀) hgrp
    simpa [Units.val_mul, Units.val_pow_eq_pow_val] using hval
  let γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) := ⟨(A_sl : Matrix _ _ _), hdet_sl⟩
  let a : Fin (Fintype.card Idx) := eIdx.symm (b₀, u_cls)
  have hmk_eq : Matrix.ProjGenLinGroup.mk
      (δ a * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL) =
      Matrix.ProjGenLinGroup.mk
        (δ₀ b₀ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) A₀) := by
    have hδ_eq : δ a =
        δ₀ b₀ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) (diagUnit (uOut u_cls))⁻¹ := by
      dsimp [δ, a]
      rw [eIdx.apply_symm_apply]
    have hγ_gl : γ.toGL = A_sl := Units.ext rfl
    have hsc_c : Matrix.GeneralLinearGroup.scalar (Fin N)
        (Units.map (algebraMap (𝓞 F₀) F₀).toMonoidHom v₀) ∈
        Subgroup.center (GL (Fin N) F₀) := by
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
      exact ⟨_, rfl⟩
    have hprod_gl : δ a * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL =
        (δ₀ b₀ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) A₀) *
          Matrix.GeneralLinearGroup.scalar (Fin N)
            (Units.map (algebraMap (𝓞 F₀) F₀).toMonoidHom v₀) := by
      rw [hδ_eq, hγ_gl]
      dsimp [A_sl]
      rw [map_mul, map_mul, map_inv]
      have hsc_map : Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀)
          (Matrix.GeneralLinearGroup.scalar (Fin N) v₀) =
          Matrix.GeneralLinearGroup.scalar (Fin N)
            (Units.map (algebraMap (𝓞 F₀) F₀).toMonoidHom v₀) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
        · simp [hij, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
      rw [hsc_map]
      simp only [mul_assoc, inv_mul_cancel_left]
      rfl
    rw [hprod_gl, map_mul, Matrix.ProjGenLinGroup.mk_eq_one.mpr hsc_c, mul_one]
  refine ⟨γ, a, fun w ↦ ?_⟩
  rw [hmk_eq]
  exact hw₀ w

/-- Raw finite-cusp `siegelSL` covering data prior to cross-place unit balancing
(`\label{def:gs-rcl-raw}`). -/
structure RawCusps (F₀ : Type*) [Field F₀] (N : ℕ) where
  /-- Number of rational cusps. -/
  numCusps : ℕ
  /-- Consecutive diagonal ratio bound `c₁ > 0`. -/
  ratioParam : ℝ
  /-- Upper-unitriangular entry bound `M₁ ≥ 0`. -/
  unipParam : ℝ
  /-- Positivity `0 < ratioParam`. -/
  posRatio : 0 < ratioParam
  /-- Nonnegativity `0 ≤ unipParam`. -/
  nonnegUnip : 0 ≤ unipParam
  /-- Rational cusp representatives in `GL_N(F₀)`. -/
  ratMat : Fin numCusps → GL (Fin N) F₀
  /-- Determinant-`1` archimedean cusp shifts in `ArchProd F₀ N`. -/
  archMat : Fin numCusps → ArchProd F₀ N
  /-- Local diagonal scaling factors at real places. -/
  realScale : Fin numCusps → RealPlace F₀ → Fin N → ℝˣ
  /-- Local diagonal scaling factors at complex places. -/
  cpxScale : Fin numCusps → ComplexPlace F₀ → Fin N → ℂˣ
  /-- Unit modulus of real scaling ratios `|s_{a,w,i} * s_{a,w,j}⁻¹| = 1`. -/
  realUnit : ∀ (a : Fin numCusps) (w : RealPlace F₀) (i j : Fin N),
    |(realScale a w i : ℝ) * ((realScale a w j)⁻¹ : ℝ)| = 1
  /-- Constancy of complex scaling factors across indices `i, j`. -/
  cpxSame : ∀ (a : Fin numCusps) (w : ComplexPlace F₀) (i j : Fin N),
    cpxScale a w i = cpxScale a w j
  /-- Exact entrywise relation between `archMat` and `ratMat` at real places. -/
  realEntry : ∀ (a b : Fin numCusps) (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀))
    (w : RealPlace F₀) (i j : Fin N),
    ((archMat b * archEmbed F₀ N γ * (archMat a)⁻¹).1 w).1 i j =
      (realScale b w i : ℝ) *
        realFieldHom w (((ratMat b *
          Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL *
            (ratMat a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j) *
        ((realScale a w j)⁻¹ : ℝ)
  /-- Exact entrywise relation between `archMat` and `ratMat` at complex places. -/
  cpxEntry : ∀ (a b : Fin numCusps) (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀))
    (w : ComplexPlace F₀) (i j : Fin N),
    ((archMat b * archEmbed F₀ N γ * (archMat a)⁻¹).2 w).1 i j =
      (cpxScale b w i : ℂ) *
        cpxFieldHom w (((ratMat b *
          Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL *
            (ratMat a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j) *
        ((cpxScale a w j)⁻¹ : ℂ)
  /-- Single-place `siegelSL` covering across all real and complex infinite places. -/
  cover : ∀ x : ArchProd F₀ N,
    ∃ (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) (a : Fin numCusps),
      (∀ w : RealPlace F₀,
        (archMat a * (archEmbed F₀ N γ * x)).1 w ∈ siegelSL ℝ N ratioParam unipParam) ∧
      (∀ w : ComplexPlace F₀,
        (archMat a * (archEmbed F₀ N γ * x)).2 w ∈ siegelSL ℂ N ratioParam unipParam)

/-- **Existence of Raw Finite-Cusp `siegelSL` Lifts (`1 ≤ N`)**: over every number field `F₀`,
`ArchProd F₀ N` admits a finite-cusp `RawCusps F₀ N` lift (`\label{thm:gs-rcl-lift}`). -/
theorem exists_raw_cusps (F₀ : Type*) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N) :
    Nonempty (RawCusps F₀ N) := by
  classical
  let inlPlace : InfinitePlace F₀ → Dynamics.NumberFieldPlace F₀ := Sum.inl
  let inrPlace : HeightOneSpectrum (𝓞 F₀) → Dynamics.NumberFieldPlace F₀ := Sum.inr
  let S_inf : Finset (Dynamics.NumberFieldPlace F₀) := Finset.univ.image inlPlace
  have hS_inf : ∀ w : InfinitePlace F₀, (Sum.inl w : Dynamics.NumberFieldPlace F₀) ∈ S_inf :=
    fun w ↦ Finset.mem_image_of_mem inlPlace (Finset.mem_univ w)
  have hno_fin : ∀ p : HeightOneSpectrum (𝓞 F₀),
      (Sum.inr p : Dynamics.NumberFieldPlace F₀) ∉ S_inf := fun p hp ↦ by
    change inrPlace p ∈ Finset.univ.image inlPlace at hp
    rcases Finset.mem_image.mp hp with ⟨w, _, hw⟩
    exact Sum.inl_ne_inr hw
  obtain ⟨r, c₁, M₁, δ, hc₁, hM₁, hcov⟩ := exists_sl_cusps F₀ hN S_inf hS_inf hno_fin
  let sR : Fin r → RealPlace F₀ → Fin N → ℝˣ := fun a w i ↦
    let detR : ℝ := (Matrix.GeneralLinearGroup.map (realFieldHom w) (δ a) :
      Matrix (Fin N) (Fin N) ℝ).det
    let sPos : ℝ := |detR| ^ (-(1 / (N : ℝ)))
    have hdet_ne : detR ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.GeneralLinearGroup.map (realFieldHom w) (δ a)).isUnit).ne_zero
    have hs_pos : 0 < sPos := Real.rpow_pos_of_pos (abs_pos.mpr hdet_ne) _
    Units.mk0 (realSign (i.1 = 0 ∧ detR < 0) * sPos)
      (mul_ne_zero (realSign_ne_zero _) hs_pos.ne')
  let sC : Fin r → ComplexPlace F₀ → Fin N → ℂˣ := fun a w _ ↦
    let detC : ℂ := (Matrix.GeneralLinearGroup.map (cpxFieldHom w) (δ a) :
      Matrix (Fin N) (Fin N) ℂ).det
    Units.mk0 (Complex.exp (-Complex.log detC / (N : ℂ))) (Complex.exp_ne_zero _)
  have hsR_unit : ∀ (a : Fin r) (w : RealPlace F₀) (i j : Fin N),
      |(sR a w i : ℝ) * ((sR a w j)⁻¹ : ℝ)| = 1 := fun a w i j ↦ by
    set detR : ℝ := (Matrix.GeneralLinearGroup.map (realFieldHom w) (δ a) :
      Matrix (Fin N) (Fin N) ℝ).det
    have hdet_ne : detR ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.GeneralLinearGroup.map (realFieldHom w) (δ a)).isUnit).ne_zero
    set sPos : ℝ := |detR| ^ (-(1 / (N : ℝ)))
    have hs_pos : 0 < sPos := Real.rpow_pos_of_pos (abs_pos.mpr hdet_ne) _
    let sgn (l : Fin N) : ℝ := realSign (l.1 = 0 ∧ detR < 0)
    have h1 : (sR a w i : ℝ) = sgn i * sPos := rfl
    have h2 : ((sR a w j)⁻¹ : ℝ) = (sgn j * sPos)⁻¹ := rfl
    rw [h1, h2, mul_inv,
      show sgn i * sPos * ((sgn j)⁻¹ * sPos⁻¹) = (sgn i * (sgn j)⁻¹) * (sPos * sPos⁻¹) by ring,
      mul_inv_cancel₀ hs_pos.ne', mul_one, abs_mul, abs_inv,
      realSign_abs (i.1 = 0 ∧ detR < 0), realSign_abs (j.1 = 0 ∧ detR < 0), inv_one, mul_one]
  have hsC_same : ∀ (a : Fin r) (w : ComplexPlace F₀) (i j : Fin N),
      sC a w i = sC a w j := fun _ _ _ _ ↦ rfl
  have hθR_det : ∀ (a : Fin r) (w : RealPlace F₀),
      (Matrix.diagonal (fun i ↦ (sR a w i : ℝ)) *
        (Matrix.GeneralLinearGroup.map (realFieldHom w) (δ a) :
          Matrix (Fin N) (Fin N) ℝ)).det = 1 := fun a w ↦ by
    set detR : ℝ := (Matrix.GeneralLinearGroup.map (realFieldHom w) (δ a) :
      Matrix (Fin N) (Fin N) ℝ).det
    have hdet_ne : detR ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.GeneralLinearGroup.map (realFieldHom w) (δ a)).isUnit).ne_zero
    set sPos : ℝ := |detR| ^ (-(1 / (N : ℝ)))
    have hs_pow : sPos ^ N = |detR|⁻¹ := by
      rw [← Real.rpow_natCast sPos N, ← Real.rpow_mul (abs_pos.mpr hdet_ne).le,
        neg_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_neg_one]
    rw [Matrix.det_mul, Matrix.det_diagonal]
    have hcoe : (∏ i : Fin N, (sR a w i : ℝ)) =
        (∏ i : Fin N, realSign (i.1 = 0 ∧ detR < 0)) * sPos ^ N := by
      have h1 : ∀ i : Fin N, (sR a w i : ℝ) = realSign (i.1 = 0 ∧ detR < 0) * sPos :=
        fun _ ↦ rfl
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hcoe, hs_pow]
    let i₀ : Fin N := ⟨0, hN⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest : (∏ i ∈ Finset.univ.erase i₀, realSign (i.1 = 0 ∧ detR < 0)) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hne : i.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
      simp [realSign, hne]
    rw [hrest, mul_one]
    rcases lt_or_gt_of_ne hdet_ne with hlt | hgt
    · have h0 : realSign ((i₀ : Fin N).1 = 0 ∧ detR < 0) = -1 := by simp [realSign, i₀, hlt]
      rw [h0, abs_of_neg hlt]
      change (-1 : ℝ) * (-detR)⁻¹ * detR = 1
      field_simp [hdet_ne]
    · have hnot : ¬ detR < 0 := not_lt.mpr hgt.le
      have h0 : realSign ((i₀ : Fin N).1 = 0 ∧ detR < 0) = 1 := by simp [realSign, i₀, hnot]
      rw [h0, abs_of_pos hgt, one_mul]
      exact inv_mul_cancel₀ hdet_ne
  have hθC_det : ∀ (a : Fin r) (w : ComplexPlace F₀),
      (Matrix.diagonal (fun i ↦ (sC a w i : ℂ)) *
        (Matrix.GeneralLinearGroup.map (cpxFieldHom w) (δ a) :
          Matrix (Fin N) (Fin N) ℂ)).det = 1 := fun a w ↦ by
    set detC : ℂ := (Matrix.GeneralLinearGroup.map (cpxFieldHom w) (δ a) :
      Matrix (Fin N) (Fin N) ℂ).det
    have hdet_ne : detC ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.GeneralLinearGroup.map (cpxFieldHom w) (δ a)).isUnit).ne_zero
    rw [Matrix.det_mul, Matrix.det_diagonal]
    have hprod : (∏ i : Fin N, (sC a w i : ℂ)) =
        (Complex.exp (-Complex.log detC / (N : ℂ))) ^ N := by
      have h1 : ∀ i : Fin N, (sC a w i : ℂ) = Complex.exp (-Complex.log detC / (N : ℂ)) :=
        fun _ ↦ rfl
      simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod, ← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
      Complex.exp_neg, Complex.exp_log hdet_ne, inv_mul_cancel₀ hdet_ne]
  let θ : Fin r → ArchProd F₀ N := fun a ↦
    (fun w ↦ ⟨Matrix.diagonal (fun i ↦ (sR a w i : ℝ)) *
        (Matrix.GeneralLinearGroup.map (realFieldHom w) (δ a) : Matrix (Fin N) (Fin N) ℝ),
      hθR_det a w⟩,
     fun w ↦ ⟨Matrix.diagonal (fun i ↦ (sC a w i : ℂ)) *
        (Matrix.GeneralLinearGroup.map (cpxFieldHom w) (δ a) : Matrix (Fin N) (Fin N) ℂ),
      hθC_det a w⟩)
  have hθ_real_entry : ∀ (a b : Fin r)
      (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) (w : RealPlace F₀) (i j : Fin N),
      ((θ b * archEmbed F₀ N γ * (θ a)⁻¹).1 w).1 i j =
        (sR b w i : ℝ) *
          realFieldHom w (((δ b *
            Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL *
              (δ a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j) *
          ((sR a w j)⁻¹ : ℝ) :=
    fun a b γ w i j ↦ diag_conj_entry (realFieldHom w) δ (fun c ↦ sR c w) (fun c ↦ (θ c).1 w)
      (fun _ ↦ rfl) a b γ i j
  have hθ_cpx_entry : ∀ (a b : Fin r)
      (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) (w : ComplexPlace F₀) (i j : Fin N),
      ((θ b * archEmbed F₀ N γ * (θ a)⁻¹).2 w).1 i j =
        (sC b w i : ℂ) *
          cpxFieldHom w (((δ b *
            Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL *
              (δ a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j) *
          ((sC a w j)⁻¹ : ℂ) :=
    fun a b γ w i j ↦ diag_conj_entry (cpxFieldHom w) δ (fun c ↦ sC c w) (fun c ↦ (θ c).2 w)
      (fun _ ↦ rfl) a b γ i j
  refine ⟨⟨r, c₁, M₁, hc₁, hM₁, δ, θ, sR, sC, hsR_unit, hsC_same,
    hθ_real_entry, hθ_cpx_entry, fun x ↦ ?_⟩⟩
  let x_inf : Dynamics.SArithmeticPGL N F₀ S_inf := fun v ↦
    match hv : v.1 with
    | .inl w =>
      if hw : w.IsReal then
        (Dynamics.pglRingEquiv (n := Fin N)
          (InfinitePlace.Completion.ringEquivRealOfIsReal hw)).symm (projSL ℝ N (x.1 ⟨w, hw⟩))
      else
        (Dynamics.pglRingEquiv (n := Fin N)
          (InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (InfinitePlace.not_isReal_iff_isComplex.mp hw))).symm
          (projSL ℂ N (x.2 ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩))
    | .inr p => False.elim (hno_fin p (hv ▸ v.2))
  have hx_inf_at : ∀ w : InfinitePlace F₀, x_inf ⟨.inl w, hS_inf w⟩ =
      if hw : w.IsReal then
        (Dynamics.pglRingEquiv (n := Fin N)
          (InfinitePlace.Completion.ringEquivRealOfIsReal hw)).symm (projSL ℝ N (x.1 ⟨w, hw⟩))
      else
        (Dynamics.pglRingEquiv (n := Fin N)
          (InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (InfinitePlace.not_isReal_iff_isComplex.mp hw))).symm
          (projSL ℂ N (x.2 ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩)) := fun _ ↦ rfl
  obtain ⟨γ_sl, aIdx, hw_all⟩ := hcov x_inf
  refine ⟨γ_sl, aIdx, ?_, ?_⟩
  · rintro ⟨w₀, hw₀⟩
    let w : RealPlace F₀ := ⟨w₀, hw₀⟩
    let eR := Dynamics.pglRingEquiv (n := Fin N)
      (InfinitePlace.Completion.ringEquivRealOfIsReal hw₀)
    have hω_w : Matrix.ProjGenLinGroup.mk
        ((Matrix.GeneralLinearGroup.map (realFieldHom w) (δ aIdx) *
          ((archEmbed F₀ N γ_sl).1 w).toGL) * (x.1 w).toGL) ∈
        Dynamics.siegelSetPGL ℝ N c₁ M₁ := by
      have h1 := hw_all w₀
      rw [Dynamics.siegelSetPGLInfinitePlace_of_isReal hw₀] at h1
      let lhsP : PGL(N, w₀.Completion) := Dynamics.globalToSArithmeticPGLHom N F₀ S_inf
        (Matrix.ProjGenLinGroup.mk (δ aIdx *
          Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ_sl.toGL))
        ⟨inlPlace w₀, hS_inf w₀⟩
      let rhsP : PGL(N, w₀.Completion) := x_inf ⟨inlPlace w₀, hS_inf w₀⟩
      have hpgl_left : eR lhsP =
          Matrix.ProjGenLinGroup.mk
            (Matrix.GeneralLinearGroup.map (realFieldHom w) (δ aIdx) *
              ((archEmbed F₀ N γ_sl).1 w).toGL) := by
        change Matrix.ProjGenLinGroup.map
          (InfinitePlace.Completion.ringEquivRealOfIsReal hw₀).toRingHom
          (Matrix.ProjGenLinGroup.map (algebraMap F₀ w₀.Completion)
            (Matrix.ProjGenLinGroup.mk _)) = _
        rw [Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.map_mk]
        congr 1
        ext i j
        simp [Matrix.mul_apply]
        rfl
      have hx_w : rhsP = eR.symm (projSL ℝ N (x.1 w)) := by
        dsimp [rhsP]
        rw [hx_inf_at w₀]
        simp only [hw₀, ↓reduceDIte]
        rfl
      have heq_in : eR (lhsP * rhsP) =
          Matrix.ProjGenLinGroup.mk
            ((Matrix.GeneralLinearGroup.map (realFieldHom w) (δ aIdx) *
              ((archEmbed F₀ N γ_sl).1 w).toGL) * (x.1 w).toGL) := by
        rw [map_mul eR lhsP rhsP, hpgl_left, hx_w, MulEquiv.apply_symm_apply, projSL_apply,
          ← map_mul]
      exact heq_in ▸ (h1 : eR (lhsP * rhsP) ∈ Dynamics.siegelSetPGL ℝ N c₁ M₁)
    rw [Dynamics.siegelSetPGL_def] at hω_w
    rcases hω_w with ⟨g₀, ⟨u, d, k, hu, huM, hd_pos, hd_rat, hk, hg₀_eq⟩, hmk_eq⟩
    obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hmk_eq
    set detR : ℝ := (Matrix.GeneralLinearGroup.map (realFieldHom w) (δ aIdx) :
      Matrix (Fin N) (Fin N) ℝ).det
    have hdet_ne : detR ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.GeneralLinearGroup.map (realFieldHom w) (δ aIdx)).isUnit).ne_zero
    set sPos : ℝ := |detR| ^ (-(1 / (N : ℝ)))
    have hs_pos : 0 < sPos := Real.rpow_pos_of_pos (abs_pos.mpr hdet_ne) _
    let sgn (i : Fin N) : ℝ := realSign (i.1 = 0 ∧ detR < 0)
    have hsgn_sq : ∀ i, sgn i * sgn i = 1 := fun i ↦ realSign_sq _
    let J_gl : GL (Fin N) ℝ :=
      TauCeti.diagGL (fun i ↦ Units.mk0 (sgn i) (realSign_ne_zero _))
    have hJ_unitary : J_gl ∈ unitarySubgroup (GL (Fin N) ℝ) := by
      rw [TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup, Matrix.mem_unitaryGroup_iff']
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [J_gl, TauCeti.diagGL_coe, Matrix.mul_apply, Matrix.diagonal_apply, hsgn_sq]
      · simp [J_gl, TauCeti.diagGL_coe, Matrix.mul_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
    let α : ℝ := sPos * (c : ℝ)
    have hα_ne : α ≠ 0 := mul_ne_zero hs_pos.ne' c.ne_zero
    have hα_abs : 0 < |α| := abs_pos.mpr hα_ne
    let ω_s : ℝ := |α|⁻¹ * α
    have hω_sq : ω_s * ω_s = 1 := by
      dsimp [ω_s]
      field_simp [hα_abs.ne']
      exact (sq_abs α).symm
    have hω_ne : ω_s ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, zero_mul] at hω_sq)
    let sω_gl : GL (Fin N) ℝ :=
      Matrix.GeneralLinearGroup.scalar (Fin N) (Units.mk0 ω_s hω_ne)
    have hsω_u : sω_gl ∈ unitarySubgroup (GL (Fin N) ℝ) := by
      rw [TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup, Matrix.mem_unitaryGroup_iff']
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [sω_gl, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
          Matrix.mul_apply, Matrix.diagonal_apply, hω_sq]
      · simp [sω_gl, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
          Matrix.mul_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
    let u' : GL (Fin N) ℝ := J_gl * u * J_gl
    have hent : ∀ i j : Fin N,
        (u' : Matrix (Fin N) (Fin N) ℝ) i j = sgn i * (u : Matrix _ _ ℝ) i j * sgn j :=
      fun i j ↦ by
        change ((J_gl * u * J_gl : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) i j = _
        rw [Units.val_mul, Units.val_mul, TauCeti.diagGL_coe, Matrix.mul_diagonal,
          Matrix.diagonal_mul]
        rfl
    have hu'_mem : u' ∈ TauCeti.upperUnitriangularGroup (Fin N) ℝ := by
      have hu_tri := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
      rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
      refine ⟨fun i j hij ↦ by rw [hent, hu_tri.isUpperTriangular hij, mul_zero, zero_mul],
        fun i ↦ by rw [hent, hu_tri.apply_diag i, mul_one, hsgn_sq i]⟩
    have hu'_M : ∀ i j : Fin N, i < j → ‖(u' : Matrix (Fin N) (Fin N) ℝ) i j‖ ≤ M₁ := by
      intro i j hij
      have hsgn_n : ∀ l, ‖sgn l‖ = 1 := fun l ↦
        (Real.norm_eq_abs (sgn l)).trans (realSign_abs _)
      rw [hent, norm_mul, norm_mul, hsgn_n i, hsgn_n j, one_mul, mul_one]
      exact huM i j hij
    let d' : Fin N → ℝ := fun i ↦ |α| * d i
    let k' : GL (Fin N) ℝ := J_gl * sω_gl * k
    rw [mem_siegelSL, Dynamics.siegelSetGL_def]
    refine ⟨u', d', k', hu'_mem, hu'_M, fun i ↦ mul_pos hα_abs (hd_pos i),
      fun i hi ↦ ?_, mul_mem (mul_mem hJ_unitary hsω_u) hk, ?_⟩
    · dsimp [d']
      nlinarith [hd_rat i hi, hα_abs]
    · have hgoal_mat : (((θ aIdx * (archEmbed F₀ N γ_sl * x)).1 w).toGL :
          Matrix (Fin N) (Fin N) ℝ) =
          Matrix.diagonal (fun i ↦ sgn i * sPos) *
            ((g₀ * Matrix.GeneralLinearGroup.scalar (Fin N) c : GL (Fin N) ℝ) :
              Matrix (Fin N) (Fin N) ℝ) := by
        have h1 := congrArg (fun M : GL (Fin N) ℝ ↦ (M : Matrix (Fin N) (Fin N) ℝ)) hc
        have hθ_val : (((θ aIdx).1 w).toGL : Matrix (Fin N) (Fin N) ℝ) =
            Matrix.diagonal (fun i ↦ sgn i * sPos) *
              (Matrix.GeneralLinearGroup.map (realFieldHom w) (δ aIdx) : Matrix _ _ ℝ) := rfl
        have hmul_toGL : ((θ aIdx * (archEmbed F₀ N γ_sl * x)).1 w).toGL =
            ((θ aIdx).1 w).toGL * (((archEmbed F₀ N γ_sl).1 w).toGL * (x.1 w).toGL) := by
          rw [← map_mul, ← map_mul]
          rfl
        rw [hmul_toGL, Units.val_mul, Units.val_mul, hθ_val, Matrix.mul_assoc]
        congr 1
        rw [← Matrix.mul_assoc, ← Units.val_mul, ← Units.val_mul, ← h1]
      rw [hgoal_mat, Units.val_mul, hg₀_eq]
      have hα_split : |α| * ω_s = α := mul_inv_cancel_left₀ hα_abs.ne' α
      dsimp only [u', d', k']
      simp only [Units.val_mul, J_gl, sω_gl, TauCeti.diagGL_coe,
        Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
      have hdiag_lhs : Matrix.diagonal (fun i ↦ sgn i * sPos) =
          Matrix.diagonal sgn * (sPos • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
        rw [← Matrix.diagonal_mul_diagonal, diag_const_smul]
      have hdiag_mid :
          Matrix.diagonal (fun i : Fin N ↦ (Units.mk0 (sgn i) (realSign_ne_zero _) : ℝ)) *
            Matrix.diagonal (fun i ↦ |α| * d i) *
            Matrix.diagonal (fun i : Fin N ↦ (Units.mk0 (sgn i) (realSign_ne_zero _) : ℝ)) *
            Matrix.diagonal (fun _ : Fin N ↦ ω_s) =
          sPos • ((c : ℝ) • Matrix.diagonal d) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.smul_apply,
            Units.val_mk0, smul_eq_mul]
          calc sgn i * (|α| * d i) * sgn i * ω_s
              = (sgn i * sgn i) * (|α| * ω_s) * d i := by ring
            _ = sPos * ((c : ℝ) * d i) := by
                rw [hsgn_sq i, hα_split, one_mul]
                dsimp [α]
                ring
        · simp [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ hij]
      have hdiag_J :
          Matrix.diagonal (fun i : Fin N ↦ (Units.mk0 (sgn i) (realSign_ne_zero _) : ℝ)) =
            Matrix.diagonal sgn := rfl
      calc Matrix.diagonal (fun i ↦ sgn i * sPos) *
              ((u : Matrix _ _ ℝ) * Matrix.diagonal d * (k : Matrix _ _ ℝ) *
                Matrix.diagonal (fun _ ↦ (c : ℝ)))
          = Matrix.diagonal sgn * (u : Matrix _ _ ℝ) *
              (sPos • ((c : ℝ) • Matrix.diagonal d)) * (k : Matrix _ _ ℝ) := by
            rw [hdiag_lhs, diag_const_smul (c : ℝ)]
            simp [Matrix.mul_assoc, smul_smul, mul_comm]
        _ = _ := by
            rw [← hdiag_mid, hdiag_J]
            simp only [Matrix.mul_assoc, Units.val_mk0]
            rfl
  · rintro ⟨w₀, hw₀⟩
    let w : ComplexPlace F₀ := ⟨w₀, hw₀⟩
    have hnot : ¬ w₀.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr hw₀
    let eC := Dynamics.pglRingEquiv (n := Fin N)
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw₀)
    have hω_w : Matrix.ProjGenLinGroup.mk
        ((Matrix.GeneralLinearGroup.map (cpxFieldHom w) (δ aIdx) *
          ((archEmbed F₀ N γ_sl).2 w).toGL) * (x.2 w).toGL) ∈
        Dynamics.siegelSetPGL ℂ N c₁ M₁ := by
      have h1 := hw_all w₀
      rw [Dynamics.siegelSetPGLInfinitePlace_of_isComplex hw₀] at h1
      let lhsP : PGL(N, w₀.Completion) := Dynamics.globalToSArithmeticPGLHom N F₀ S_inf
        (Matrix.ProjGenLinGroup.mk (δ aIdx *
          Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ_sl.toGL))
        ⟨inlPlace w₀, hS_inf w₀⟩
      let rhsP : PGL(N, w₀.Completion) := x_inf ⟨inlPlace w₀, hS_inf w₀⟩
      have hpgl_left : eC lhsP =
          Matrix.ProjGenLinGroup.mk
            (Matrix.GeneralLinearGroup.map (cpxFieldHom w) (δ aIdx) *
              ((archEmbed F₀ N γ_sl).2 w).toGL) := by
        change Matrix.ProjGenLinGroup.map
          (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw₀).toRingHom
          (Matrix.ProjGenLinGroup.map (algebraMap F₀ w₀.Completion)
            (Matrix.ProjGenLinGroup.mk _)) = _
        rw [Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.map_mk]
        congr 1
        ext i j
        simp [Matrix.mul_apply]
        rfl
      have hx_w : rhsP = eC.symm (projSL ℂ N (x.2 w)) := by
        dsimp [rhsP]
        rw [hx_inf_at w₀]
        simp only [hnot, ↓reduceDIte]
        rfl
      have heq_in : eC (lhsP * rhsP) =
          Matrix.ProjGenLinGroup.mk
            ((Matrix.GeneralLinearGroup.map (cpxFieldHom w) (δ aIdx) *
              ((archEmbed F₀ N γ_sl).2 w).toGL) * (x.2 w).toGL) := by
        rw [map_mul eC lhsP rhsP, hpgl_left, hx_w, MulEquiv.apply_symm_apply, projSL_apply,
          ← map_mul]
      exact heq_in ▸ (h1 : eC (lhsP * rhsP) ∈ Dynamics.siegelSetPGL ℂ N c₁ M₁)
    rw [Dynamics.siegelSetPGL_def] at hω_w
    rcases hω_w with ⟨g₀, ⟨u, d, k, hu, huM, hd_pos, hd_rat, hk, hg₀_eq⟩, hmk_eq⟩
    obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hmk_eq
    set detC : ℂ := (Matrix.GeneralLinearGroup.map (cpxFieldHom w) (δ aIdx) :
      Matrix (Fin N) (Fin N) ℂ).det
    let ζ : ℂ := Complex.exp (-Complex.log detC / (N : ℂ))
    let α : ℂ := ζ * (c : ℂ)
    have hα_ne : α ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) c.ne_zero
    have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα_ne
    let ω_c : ℂ := ((‖α‖⁻¹ : ℝ) : ℂ) * α
    have hω_norm : ‖ω_c‖ = 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_pos),
        inv_mul_cancel₀ hα_pos.ne']
    have hω_star : star ω_c * ω_c = 1 := by
      have h2 : star ω_c * ω_c = ((‖ω_c‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow]
        rfl
      rw [h2, hω_norm, one_pow, Complex.ofReal_one]
    have hω_ne : ω_c ≠ 0 := fun h0 ↦ one_ne_zero (by rwa [h0, norm_zero, eq_comm] at hω_norm)
    let sω_gl : GL (Fin N) ℂ := Matrix.GeneralLinearGroup.scalar (Fin N) (Units.mk0 ω_c hω_ne)
    have hsω_u : sω_gl ∈ unitarySubgroup (GL (Fin N) ℂ) := by
      rw [TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup, Matrix.mem_unitaryGroup_iff']
      ext i j
      by_cases hij : i = j
      · subst hij
        simpa [sω_gl, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
          Matrix.mul_apply, Matrix.diagonal_apply] using hω_star
      · simp [sω_gl, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
          Matrix.mul_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
    let d' : Fin N → ℝ := fun i ↦ ‖α‖ * d i
    rw [mem_siegelSL, Dynamics.siegelSetGL_def]
    refine ⟨u, d', sω_gl * k, hu, huM, fun i ↦ mul_pos hα_pos (hd_pos i),
      fun i hi ↦ ?_, mul_mem hsω_u hk, ?_⟩
    · dsimp [d']
      nlinarith [hd_rat i hi, hα_pos]
    · have hgoal_mat : (((θ aIdx * (archEmbed F₀ N γ_sl * x)).2 w).toGL :
          Matrix (Fin N) (Fin N) ℂ) =
          Matrix.diagonal (fun _ ↦ ζ) *
            ((g₀ * Matrix.GeneralLinearGroup.scalar (Fin N) c : GL (Fin N) ℂ) :
              Matrix (Fin N) (Fin N) ℂ) := by
        have h1 := congrArg (fun M : GL (Fin N) ℂ ↦ (M : Matrix (Fin N) (Fin N) ℂ)) hc
        have hθ_val : (((θ aIdx).2 w).toGL : Matrix (Fin N) (Fin N) ℂ) =
            Matrix.diagonal (fun _ ↦ ζ) *
              (Matrix.GeneralLinearGroup.map (cpxFieldHom w) (δ aIdx) : Matrix _ _ ℂ) := rfl
        have hmul_toGL : ((θ aIdx * (archEmbed F₀ N γ_sl * x)).2 w).toGL =
            ((θ aIdx).2 w).toGL * (((archEmbed F₀ N γ_sl).2 w).toGL * (x.2 w).toGL) := by
          rw [← map_mul, ← map_mul]
          rfl
        rw [hmul_toGL, Units.val_mul, Units.val_mul, hθ_val, Matrix.mul_assoc]
        congr 1
        rw [← Matrix.mul_assoc, ← Units.val_mul, ← Units.val_mul, ← h1]
      rw [hgoal_mat, Units.val_mul, hg₀_eq]
      have hα_split : (‖α‖ : ℂ) * ω_c = α := by
        dsimp [ω_c]
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hα_pos.ne', Complex.ofReal_one,
          one_mul]
      dsimp only [d']
      simp only [Units.val_mul, sω_gl, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
      have hdiag_mid :
          Matrix.diagonal (fun i : Fin N ↦ ((‖α‖ * d i : ℝ) : ℂ)) *
            Matrix.diagonal (fun _ : Fin N ↦ ω_c) =
          ζ • ((c : ℂ) • Matrix.diagonal (fun i ↦ (d i : ℂ))) := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Complex.ofReal_mul, smul_eq_mul]
          calc (‖α‖ : ℂ) * (d i : ℂ) * ω_c
              = ((‖α‖ : ℂ) * ω_c) * (d i : ℂ) := by ring
            _ = ζ * ((c : ℂ) * (d i : ℂ)) := by
                rw [hα_split]
                dsimp [α]
                ring
        · simp [Matrix.diagonal_apply_ne _ hij]
      calc Matrix.diagonal (fun _ ↦ ζ) *
              ((u : Matrix _ _ ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) * (k : Matrix _ _ ℂ) *
                Matrix.diagonal (fun _ ↦ (c : ℂ)))
          = (u : Matrix _ _ ℂ) *
              (ζ • ((c : ℂ) • Matrix.diagonal (fun i ↦ (d i : ℂ)))) * (k : Matrix _ _ ℂ) := by
            rw [diag_const_smul ζ, diag_const_smul (c : ℂ)]
            simp [Matrix.mul_assoc, smul_smul, mul_comm]
        _ = _ := by
            rw [← hdiag_mid]
            simp only [Matrix.mul_assoc, Units.val_mk0]
            rfl

/-- Chosen raw finite-cusp `siegelSL` lift `rawCusps F₀ hN` (`\label{thm:gs-rcl-lift}`). -/
@[expose] def rawCusps (F₀ : Type*) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N) :
    RawCusps F₀ N :=
  Classical.choice (exists_raw_cusps F₀ hN)

/-- Positivity of `(rawCusps F₀ hN).ratioParam` (`\label{thm:gs-rcl-lift}`). -/
@[scoped simp]
theorem rawCusps_posRatio (F₀ : Type*) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N) :
    0 < (rawCusps F₀ hN).ratioParam :=
  (rawCusps F₀ hN).posRatio

/-! ### 3. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness exercising `RawCusps`, `exists_raw_cusps`, and `rawCusps` over `ℚ` at rank `12`
(`\label{prop:gs-rcl-ground}`). -/
theorem ground_cusp_lift :
    Nonempty (RawCusps ℚ 12) ∧ 0 < (rawCusps ℚ (by omega : 1 ≤ 12)).ratioParam :=
  ⟨exists_raw_cusps ℚ (by omega), rawCusps_posRatio ℚ (by omega)⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.RationalCuspLift

end
