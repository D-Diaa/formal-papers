module

public import PaperLib.Algebra.Vertex.EllipticBoson.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Wick Contraction and Clavelli--Shapiro Bosonic Fock Trace Formulas

This module develops the complex-analytic theory of normal-ordered bosonic exponentials on the
multi-species Fock space `PaperLib.EllipticBoson.MultiFock ι ℂ` and its completion
`PaperLib.EllipticBoson.CompletedFock ι ℂ`:

- **Completed annihilation exponentials and analytic Wick contraction**: the infinite-mode action
  `EllipticBoson.expAnnihilApply` on `CompletedFock ι ℂ`, agreement on polynomial states,
  single-mode and multi-mode Baker--Campbell--Hausdorff / Wick contraction for arbitrary
  absolutely summable mode pairings `Summable (fun p ↦ ‖B p * A p‖)`, pairwise normal-ordered
  composition `EllipticBoson.normalOrderedExpApply_normalOrderedExp`, and the $k$-point Wick
  contraction formula `EllipticBoson.iterNormalOrderedExp_eq`.
- **Clavelli--Shapiro graded bosonic Fock trace formula**: the $q$-graded trace
  `EllipticBoson.bosonicFockTrace`, degree-$d$ finite-dimensional trace
  `EllipticBoson.bosonicDegTrace`, bosonic partition function
  `EllipticBoson.bosonicPartitionFunction`, Euler product representation and nonvanishing on the
  open unit disk `‖q‖ < 1`, the Clavelli--Shapiro trace identity
  `EllipticBoson.bosonicFockTrace_normalOrderedExp`, and its $k$-point specialization
  `EllipticBoson.bosonicFockTrace_iterNormalOrderedExp`.
- **Nontrivial witnesses**: positive and negative witnesses for the Fock space, canonical
  commutation relations, analytic Wick contraction, twisted lattice algebras, `IsLatticeCocycle`,
  and the Clavelli--Shapiro trace.

## Main declarations

- `EllipticBoson.singleMode_wick_hasSum`, `EllipticBoson.expAnnihilApply`,
  `EllipticBoson.expAnnihilApply_toCompleted`, `EllipticBoson.expAnnihilApply_expCreate_single`,
  `EllipticBoson.expAnnihilApply_expCreate`, `EllipticBoson.expAnnihilApply_expCreate_finset`.
- `EllipticBoson.normalOrderedExpApply`, `EllipticBoson.normalOrderedExpApply_toCompleted`,
  `EllipticBoson.normalOrderedExpApply_normalOrderedExp`, `EllipticBoson.iterNormalOrderedExp`,
  `EllipticBoson.iterNormalOrderedExp_eq`.
- `EllipticBoson.singleMode_bosonicTrace_hasSum`, `EllipticBoson.bosonicFockTrace`,
  `EllipticBoson.bosonicDegTrace`, `EllipticBoson.bosonicFockTrace_eq_tsum_degTrace`,
  `EllipticBoson.bosonicPartitionFunction`, `EllipticBoson.hasProd_bosonicPartitionFunction`,
  `EllipticBoson.bosonicPartitionFunction_eq_tprod`,
  `EllipticBoson.bosonicPartitionFunction_ne_zero`,
  `EllipticBoson.bosonicFockTrace_normalOrderedExp`,
  `EllipticBoson.bosonicFockTrace_iterNormalOrderedExp`.
- `EllipticBoson.nontrivial_multiFock_rank1`, `EllipticBoson.nontrivial_multiFock_rank2`,
  `EllipticBoson.witness_rank2_noncomm_and_comm`, `EllipticBoson.witness_wick_contraction`,
  `EllipticBoson.witness_twistedLattice_noncomm`, `EllipticBoson.witness_not_isLatticeCocycle`,
  `EllipticBoson.witness_clavelliShapiro_trace`.
-/

namespace EllipticBoson

section AnalyticHelpers

private theorem hasSum_finsupp_prod_on {κ : Type*} (S : Finset κ) (F : κ → ℕ → ℂ)
    (hmode : ∀ p ∈ S, Summable fun d ↦ ‖F p d‖) :
    HasSum (fun δ : {δ : κ →₀ ℕ // δ.support ⊆ S} ↦ ∏ p ∈ S, F p (δ.1 p))
      (∏ p ∈ S, ∑' d : ℕ, F p d) ∧
    Summable (fun δ : {δ : κ →₀ ℕ // δ.support ⊆ S} ↦ ‖∏ p ∈ S, F p (δ.1 p)‖) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have huniq : Unique {δ : κ →₀ ℕ // δ.support ⊆ ∅} :=
      { default := ⟨0, by simp⟩
        uniq := fun δ ↦ Subtype.ext (Finsupp.support_eq_empty.mp (Finset.subset_empty.mp δ.2)) }
    have : Fintype {δ : κ →₀ ℕ // δ.support ⊆ ∅} := Fintype.ofSubsingleton ⟨0, by simp⟩
    exact ⟨by simp, Summable.of_finite⟩
  | insert a s ha ih =>
    obtain ⟨ihSum, ihNorm⟩ := ih fun p hp ↦ hmode p (Finset.mem_insert_of_mem hp)
    have haNorm : Summable fun d ↦ ‖F a d‖ := hmode a (Finset.mem_insert_self a s)
    let e : (ℕ × {δ : κ →₀ ℕ // δ.support ⊆ s}) ≃ {δ : κ →₀ ℕ // δ.support ⊆ insert a s} :=
      { toFun := fun ⟨d, δ⟩ ↦ ⟨Finsupp.single a d + δ.1, fun p hp ↦ by
          rcases Finset.mem_union.mp (Finsupp.support_add hp) with h1 | h2
          · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]
            exact Finset.mem_insert_self a s
          · exact Finset.mem_insert_of_mem (δ.2 h2)⟩
        invFun := fun δ ↦ ⟨δ.1 a, ⟨δ.1.erase a, fun p hp ↦ by
          rw [Finsupp.support_erase, Finset.mem_erase] at hp
          exact (Finset.mem_insert.mp (δ.2 hp.2)).resolve_left hp.1⟩⟩
        left_inv := fun ⟨d, δ⟩ ↦ by
          have haδ : δ.1 a = 0 := Finsupp.notMem_support_iff.mp fun h ↦ ha (δ.2 h)
          refine Prod.ext (by simp [haδ]) (Subtype.ext (Finsupp.ext fun p ↦ ?_))
          by_cases hp : p = a
          · subst hp; simp [haδ]
          · simp [Finsupp.erase_ne hp]
        right_inv := fun δ ↦ Subtype.ext <| Finsupp.ext fun p ↦ by
          by_cases hp : p = a
          · subst hp; simp
          · change (Finsupp.single a (δ.1 a)) p + (δ.1.erase a) p = δ.1 p
            rw [Finsupp.single_eq_of_ne hp, zero_add, Finsupp.erase_ne hp] }
    have hpe : ∀ x : ℕ × {δ : κ →₀ ℕ // δ.support ⊆ s},
        (∏ p ∈ insert a s, F p ((e x).1 p)) = F a x.1 * ∏ p ∈ s, F p (x.2.1 p) := fun ⟨d, δ⟩ ↦ by
      have haδ : δ.1 a = 0 := Finsupp.notMem_support_iff.mp fun h ↦ ha (δ.2 h)
      dsimp [e]; rw [Finset.prod_insert ha]; congr 1
      · simp [haδ]
      · refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hpa : p ≠ a := fun h ↦ ha (h ▸ hp)
        change F p ((Finsupp.single a d) p + δ.1 p) = F p (δ.1 p)
        rw [Finsupp.single_eq_of_ne hpa, zero_add]
    have hnormP : Summable fun x : ℕ × {δ : κ →₀ ℕ // δ.support ⊆ s} ↦
        ‖F a x.1 * ∏ p ∈ s, F p (x.2.1 p)‖ := by
      simpa [norm_mul] using
        haNorm.mul_of_nonneg ihNorm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hmulS : HasSum (fun x : ℕ × {δ : κ →₀ ℕ // δ.support ⊆ s} ↦
        F a x.1 * ∏ p ∈ s, F p (x.2.1 p))
        ((∑' d : ℕ, F a d) * ∏ p ∈ s, ∑' d : ℕ, F p d) := by
      rw [← ihSum.tsum_eq, tsum_mul_tsum_of_summable_norm haNorm ihNorm]
      exact hnormP.of_norm.hasSum
    rw [Finset.prod_insert ha]
    refine ⟨?_, ?_⟩
    · rw [← e.hasSum_iff]
      exact hmulS.congr_fun fun x ↦ by dsimp [Function.comp]; exact hpe x
    · rw [← e.summable_iff]
      exact hnormP.congr fun x ↦ by dsimp [Function.comp]; exact congrArg norm (hpe x).symm

private theorem hasSum_finsupp_prod_of_hasProd {κ : Type*} {G : κ → ℕ → ℂ} {P : ℂ}
    {u : κ → ℝ} (hu : Summable u) (hu_nonneg : ∀ q, 0 ≤ u q)
    (hG0 : ∀ q, G q 0 = 1)
    (hmode : ∀ q, Summable fun d ↦ ‖G q d‖)
    (hmode_le : ∀ q, (∑' d : ℕ, ‖G q d‖) ≤ Real.exp (u q))
    (hprod : HasProd (fun q : κ ↦ ∑' d : ℕ, G q d) P) :
    Summable (fun δ : κ →₀ ℕ ↦ ‖∏ q ∈ δ.support, G q (δ q)‖) ∧
    HasSum (fun δ : κ →₀ ℕ ↦ ∏ q ∈ δ.support, G q (δ q)) P := by
  classical
  have hsupp_prod : ∀ (S : Finset κ) (δ : {δ : κ →₀ ℕ // δ.support ⊆ S}),
      (∏ q ∈ δ.1.support, G q (δ.1 q)) = ∏ q ∈ S, G q (δ.1 q) := fun S δ ↦
    Finset.prod_subset δ.2 fun q _ hq ↦ by rw [Finsupp.notMem_support_iff.mp hq, hG0]
  have hglobNorm : Summable fun δ : κ →₀ ℕ ↦ ‖∏ q ∈ δ.support, G q (δ q)‖ := by
    refine summable_of_sum_le (c := Real.exp (∑' q : κ, u q)) (fun _ ↦ norm_nonneg _) fun T ↦ ?_
    let S : Finset κ := T.biUnion Finsupp.support
    obtain ⟨hSumR, hNormS⟩ := hasSum_finsupp_prod_on S (fun q d ↦ (‖G q d‖ : ℂ))
      fun q _ ↦ by simpa using hmode q
    have hreal_tsum : (∑' δ : {δ : κ →₀ ℕ // δ.support ⊆ S}, ‖∏ q ∈ S, G q (δ.1 q)‖) =
        ∏ q ∈ S, ∑' d : ℕ, ‖G q d‖ := by
      have h1 := congrArg Complex.re hSumR.tsum_eq
      have hL : (∑' δ : {δ : κ →₀ ℕ // δ.support ⊆ S}, ∏ q ∈ S, (‖G q (δ.1 q)‖ : ℂ)) =
          ((∑' δ : {δ : κ →₀ ℕ // δ.support ⊆ S}, ‖∏ q ∈ S, G q (δ.1 q)‖ : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]; exact tsum_congr fun δ ↦ by rw [norm_prod, Complex.ofReal_prod]
      have hR : (∏ q ∈ S, ∑' d : ℕ, (‖G q d‖ : ℂ)) = ((∏ q ∈ S, ∑' d : ℕ, ‖G q d‖ : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        exact Finset.prod_congr rfl fun _ _ ↦ (Complex.ofReal_tsum _).symm
      rw [hL, hR, Complex.ofReal_re, Complex.ofReal_re] at h1; exact h1
    let emb : {x : κ →₀ ℕ // x ∈ T} ↪ {δ : κ →₀ ℕ // δ.support ⊆ S} :=
      ⟨fun x ↦ ⟨x.1, Finset.subset_biUnion_of_mem Finsupp.support x.2⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    let T' : Finset {δ : κ →₀ ℕ // δ.support ⊆ S} := T.attach.map emb
    have hT_eq : (∑ δ ∈ T, ‖∏ q ∈ δ.support, G q (δ q)‖) =
        ∑ δ ∈ T', ‖∏ q ∈ S, G q (δ.1 q)‖ := by
      rw [Finset.sum_map, ← Finset.sum_attach T]
      exact Finset.sum_congr rfl fun x _ ↦ congrArg norm (hsupp_prod S (emb x))
    have hNormS' : Summable fun δ : {δ : κ →₀ ℕ // δ.support ⊆ S} ↦ ‖∏ q ∈ S, G q (δ.1 q)‖ := by
      simpa [norm_prod] using hNormS
    calc
      ∑ δ ∈ T, ‖∏ q ∈ δ.support, G q (δ q)‖ = ∑ δ ∈ T', ‖∏ q ∈ S, G q (δ.1 q)‖ := hT_eq
      _ ≤ ∑' δ : {δ : κ →₀ ℕ // δ.support ⊆ S}, ‖∏ q ∈ S, G q (δ.1 q)‖ :=
        hNormS'.sum_le_tsum T' fun _ _ ↦ norm_nonneg _
      _ = ∏ q ∈ S, ∑' d : ℕ, ‖G q d‖ := hreal_tsum
      _ ≤ ∏ q ∈ S, Real.exp (u q) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun q _ ↦ hmode_le q
      _ = Real.exp (∑ q ∈ S, u q) := (Real.exp_sum S u).symm
      _ ≤ Real.exp (∑' q : κ, u q) :=
        Real.exp_le_exp.mpr (hu.sum_le_tsum S fun q _ ↦ hu_nonneg q)
  have hglob : Summable fun δ : κ →₀ ℕ ↦ ∏ q ∈ δ.support, G q (δ q) := hglobNorm.of_norm
  refine ⟨hglobNorm, ?_⟩
  suffices heq : (∑' δ : κ →₀ ℕ, ∏ q ∈ δ.support, G q (δ q)) = P by
    rw [← heq]; exact hglob.hasSum
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨S₁, hS₁⟩ := Metric.tendsto_atTop.mp hprod (ε / 2) hε2
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hglobNorm.hasSum (ε / 2) hε2
  let S : Finset κ := S₁ ∪ T₀.biUnion Finsupp.support
  have hPdist : ‖(∏ q ∈ S, ∑' d : ℕ, G q d) - P‖ < ε / 2 := by
    simpa [dist_eq_norm] using hS₁ S Finset.subset_union_left
  obtain ⟨hSumS, _⟩ := hasSum_finsupp_prod_on S G fun q _ ↦ hmode q
  let f : (κ →₀ ℕ) → ℂ := fun δ ↦ ∏ q ∈ δ.support, G q (δ q)
  let Aset : Set (κ →₀ ℕ) := {δ | δ.support ⊆ S}
  have hSumS' : (∑' δ : Aset, f δ.1) = ∏ q ∈ S, ∑' d : ℕ, G q d := by
    rw [← hSumS.tsum_eq]; exact tsum_congr (hsupp_prod S)
  have hLdist : ‖(∑' δ : κ →₀ ℕ, f δ) - ∏ q ∈ S, ∑' d : ℕ, G q d‖ < ε / 2 := by
    have hsplit : (∑' δ : κ →₀ ℕ, f δ) = (∑' δ : Aset, f δ.1) + (∑' δ : ↑Asetᶜ, f δ.1) :=
      (hglob.tsum_subtype_add_tsum_subtype_compl Aset).symm
    rw [← hSumS', hsplit, add_sub_cancel_left]
    have hle1 : ‖∑' δ : ↑Asetᶜ, f δ.1‖ ≤ ∑' δ : ↑Asetᶜ, ‖f δ.1‖ :=
      norm_tsum_le_tsum_norm (hglobNorm.subtype _)
    have hsub_compl : Asetᶜ ⊆ (T₀ : Set (κ →₀ ℕ))ᶜ := fun δ hnot hmem ↦
      hnot ((Finset.subset_biUnion_of_mem Finsupp.support hmem).trans Finset.subset_union_right)
    have hle2 : (∑' δ : ↑Asetᶜ, ‖f δ.1‖) ≤ (∑' δ : κ →₀ ℕ, ‖f δ‖) - ∑ δ ∈ T₀, ‖f δ‖ := by
      have hts := hglobNorm.tsum_subtype_add_tsum_subtype_compl (T₀ : Set (κ →₀ ℕ))
      have hT0eq : (∑' δ : (T₀ : Set (κ →₀ ℕ)), ‖f δ.1‖) = ∑ δ ∈ T₀, ‖f δ‖ := by
        rw [tsum_fintype, ← Finset.sum_attach T₀]; rfl
      have hsuble : (∑' δ : ↑Asetᶜ, ‖f δ.1‖) ≤ ∑' δ : ↑(T₀ : Set (κ →₀ ℕ))ᶜ, ‖f δ.1‖ := by
        rw [tsum_subtype Asetᶜ fun δ ↦ ‖f δ‖,
          tsum_subtype (T₀ : Set (κ →₀ ℕ))ᶜ fun δ ↦ ‖f δ‖]
        exact (hglobNorm.indicator _).tsum_le_tsum
          (Set.indicator_le_indicator_of_subset hsub_compl fun _ ↦ norm_nonneg _)
          (hglobNorm.indicator _)
      linarith
    have hT0lt : (∑' δ : κ →₀ ℕ, ‖f δ‖) - ∑ δ ∈ T₀, ‖f δ‖ < ε / 2 := by
      have h1 := hT₀ T₀ le_rfl
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
        (hglobNorm.sum_le_tsum T₀ fun _ _ ↦ norm_nonneg _)), neg_sub] at h1
      exact h1
    exact lt_of_le_of_lt (hle1.trans hle2) hT0lt
  rw [dist_eq_norm]
  calc
    ‖(∑' δ : κ →₀ ℕ, f δ) - P‖
        = ‖((∑' δ : κ →₀ ℕ, f δ) - ∏ q ∈ S, ∑' d : ℕ, G q d) +
            ((∏ q ∈ S, ∑' d : ℕ, G q d) - P)‖ := by ring_nf
    _ ≤ ‖(∑' δ : κ →₀ ℕ, f δ) - ∏ q ∈ S, ∑' d : ℕ, G q d‖ +
        ‖(∏ q ∈ S, ∑' d : ℕ, G q d) - P‖ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hLdist.le hPdist.le
    _ = ε := add_halves ε

private theorem hasSum_finsupp_exp {κ : Type*} {c : κ → ℂ} (hc : Summable fun q ↦ ‖c q‖) :
    Summable (fun δ : κ →₀ ℕ ↦ ‖∏ q ∈ δ.support, c q ^ (δ q) / ((δ q).factorial : ℂ)‖) ∧
    HasSum (fun δ : κ →₀ ℕ ↦ ∏ q ∈ δ.support, c q ^ (δ q) / ((δ q).factorial : ℂ))
      (Complex.exp (∑' q : κ, c q)) := by
  let G : κ → ℕ → ℂ := fun q d ↦ c q ^ d / (d.factorial : ℂ)
  have hmode_val : ∀ q, (∑' d : ℕ, G q d) = Complex.exp (c q) := fun q ↦ by
    simp [G, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hmode_norm : ∀ q, (∑' d : ℕ, ‖G q d‖) = Real.exp ‖c q‖ := fun q ↦ by
    have hexp := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ‖c q‖
    rw [← Real.exp_eq_exp_ℝ] at hexp
    exact (hexp.congr_fun fun d ↦ by simp [G, norm_pow]).tsum_eq
  have hG0 : ∀ q, G q 0 = 1 := fun q ↦ by simp [G]
  have hmode : ∀ q, Summable fun d ↦ ‖G q d‖ := fun q ↦ by
    simpa [G, norm_div, norm_pow] using Real.summable_pow_div_factorial ‖c q‖
  have hprod : HasProd (fun q : κ ↦ ∑' d : ℕ, G q d) (Complex.exp (∑' q : κ, c q)) := by
    have he := hc.of_norm.hasSum.cexp
    simpa [Function.comp_def, hmode_val] using he
  exact hasSum_finsupp_prod_of_hasProd (G := G) hc (fun _ ↦ norm_nonneg _)
    hG0 hmode (fun q ↦ (hmode_norm q).le) hprod

end AnalyticHelpers

end EllipticBoson

@[expose] public section

namespace EllipticBoson

open PaperLib.EllipticBoson

section AnalyticWick

/-- Single-mode analytic Wick contraction identity over `ℂ`. -/
theorem singleMode_wick_hasSum (A B : ℂ) (a b : ℕ) :
    Summable (fun d : ℕ ↦
      ‖if b ≤ a + d then ((a + d).choose d : ℂ) * B ^ d *
        (A ^ (a + d - b) / (((a + d - b).factorial : ℂ))) else 0‖) ∧
    HasSum (fun d : ℕ ↦
      if b ≤ a + d then ((a + d).choose d : ℂ) * B ^ d *
        (A ^ (a + d - b) / (((a + d - b).factorial : ℂ))) else 0)
      (Complex.exp (B * A) *
        ∑ c ∈ Finset.range (min a b + 1),
          (A ^ (a - c) / (((a - c).factorial : ℂ))) * (((b.choose c : ℂ) * B ^ (b - c)))) := by
  have hsingle : ∀ c ∈ Finset.range (min a b + 1),
      HasSum (fun d : ℕ ↦
        if b - c ≤ d then
          ((B * A) ^ (d - (b - c)) / (((d - (b - c)).factorial : ℂ))) *
            ((A ^ (a - c) / (((a - c).factorial : ℂ))) * ((b.choose c : ℂ) * B ^ (b - c)))
        else 0)
        (Complex.exp (B * A) *
          ((A ^ (a - c) / (((a - c).factorial : ℂ))) * ((b.choose c : ℂ) * B ^ (b - c)))) ∧
      Summable (fun d : ℕ ↦
        ‖if b - c ≤ d then
          ((B * A) ^ (d - (b - c)) / (((d - (b - c)).factorial : ℂ))) *
            ((A ^ (a - c) / (((a - c).factorial : ℂ))) * ((b.choose c : ℂ) * B ^ (b - c)))
        else 0‖) := fun c _ ↦ by
    have hexp : HasSum (fun s : ℕ ↦ (B * A) ^ s / (s.factorial : ℂ)) (Complex.exp (B * A)) := by
      simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (B * A)
    have hnorm_exp : Summable (fun s : ℕ ↦ ‖(B * A) ^ s / (s.factorial : ℂ)‖) := by
      simpa [norm_div, norm_pow] using Real.summable_pow_div_factorial ‖B * A‖
    set K := (A ^ (a - c) / (((a - c).factorial : ℂ))) * ((b.choose c : ℂ) * B ^ (b - c))
    refine ⟨?_, ?_⟩
    · rw [← hasSum_nat_add_iff' (b - c)]
      have hfin : ∑ i ∈ Finset.range (b - c),
          (if b - c ≤ i then ((B * A) ^ (i - (b - c)) / (((i - (b - c)).factorial : ℂ))) * K
            else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          simp [show ¬ b - c ≤ i from by have := Finset.mem_range.mp hi; omega]
      rw [hfin, sub_zero]
      exact (hexp.mul_right K).congr_fun fun _ ↦ by simp
    · rw [← summable_nat_add_iff (b - c)]
      exact (hnorm_exp.mul_right ‖K‖).congr fun _ ↦ by simp
  have hvand : ∀ d : ℕ,
      (∑ c ∈ Finset.range (min a b + 1),
        if b - c ≤ d then
          ((B * A) ^ (d - (b - c)) / (((d - (b - c)).factorial : ℂ))) *
            ((A ^ (a - c) / (((a - c).factorial : ℂ))) * ((b.choose c : ℂ) * B ^ (b - c)))
        else 0) =
      if b ≤ a + d then ((a + d).choose d : ℂ) * B ^ d *
        (A ^ (a + d - b) / (((a + d - b).factorial : ℂ))) else 0 := fun d ↦ by
    by_cases hbad : b ≤ a + d
    · simp only [hbad, ↓reduceIte]
      have hterm : ∀ c ∈ Finset.range (min a b + 1),
          (if b - c ≤ d then
            ((B * A) ^ (d - (b - c)) / (((d - (b - c)).factorial : ℂ))) *
              ((A ^ (a - c) / (((a - c).factorial : ℂ))) * ((b.choose c : ℂ) * B ^ (b - c)))
          else 0) =
          (((a.choose c * d.choose (b - c) : ℕ) : ℂ) *
            ((b.factorial : ℂ) / ((a.factorial : ℂ) * (d.factorial : ℂ)))) *
            (B ^ d * A ^ (a + d - b)) := fun c hc ↦ by
        rw [Finset.mem_range] at hc
        by_cases hbc : b - c ≤ d
        · simp only [hbc, ↓reduceIte]
          have hfa : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hfd : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hfac : (((a - c).factorial : ℂ)) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hfdc : (((d - (b - c)).factorial : ℂ)) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hca_eq : (a.choose c : ℂ) * (c.factorial : ℂ) * (((a - c).factorial : ℂ)) =
              (a.factorial : ℂ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show c ≤ a by omega)
          have hcb_eq : (b.choose c : ℂ) * (c.factorial : ℂ) * (((b - c).factorial : ℂ)) =
              (b.factorial : ℂ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show c ≤ b by omega)
          have hcd_eq : (d.choose (b - c) : ℂ) * (((b - c).factorial : ℂ)) *
              (((d - (b - c)).factorial : ℂ)) = (d.factorial : ℂ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hbc
          have hpowB : B ^ (d - (b - c)) * B ^ (b - c) = B ^ d := by
            rw [← pow_add, Nat.sub_add_cancel hbc]
          have hpowA : A ^ (d - (b - c)) * A ^ (a - c) = A ^ (a + d - b) := by
            rw [← pow_add]; congr 1; omega
          have hrat : (b.choose c : ℂ) /
              ((((d - (b - c)).factorial : ℂ)) * (((a - c).factorial : ℂ))) =
              ((a.choose c * d.choose (b - c) : ℕ) : ℂ) *
                ((b.factorial : ℂ) / ((a.factorial : ℂ) * (d.factorial : ℂ))) := by
            rw [Nat.cast_mul, div_eq_iff (mul_ne_zero hfdc hfac)]
            symm
            calc
              (a.choose c : ℂ) * (d.choose (b - c) : ℂ) *
                  ((b.factorial : ℂ) / ((a.factorial : ℂ) * (d.factorial : ℂ))) *
                  (((d - (b - c)).factorial : ℂ) * ((a - c).factorial : ℂ))
                  = ((b.choose c : ℂ) *
                      ((a.choose c : ℂ) * (c.factorial : ℂ) * ((a - c).factorial : ℂ)) *
                      ((d.choose (b - c) : ℂ) * ((b - c).factorial : ℂ) *
                        ((d - (b - c)).factorial : ℂ))) /
                    ((a.factorial : ℂ) * (d.factorial : ℂ)) := by rw [← hcb_eq]; ring
              _ = ((b.choose c : ℂ) * (a.factorial : ℂ) * (d.factorial : ℂ)) /
                    ((a.factorial : ℂ) * (d.factorial : ℂ)) := by rw [hca_eq, hcd_eq]
              _ = (b.choose c : ℂ) := by field_simp [hfa, hfd]
          rw [mul_pow]
          calc
            B ^ (d - (b - c)) * A ^ (d - (b - c)) / (((d - (b - c)).factorial : ℂ)) *
                (A ^ (a - c) / (((a - c).factorial : ℂ)) * ((b.choose c : ℂ) * B ^ (b - c)))
                = ((b.choose c : ℂ) /
                    ((((d - (b - c)).factorial : ℂ)) * (((a - c).factorial : ℂ)))) *
                  ((B ^ (d - (b - c)) * B ^ (b - c)) * (A ^ (d - (b - c)) * A ^ (a - c))) := by
                  ring
            _ = (((a.choose c * d.choose (b - c) : ℕ) : ℂ) *
                  ((b.factorial : ℂ) / ((a.factorial : ℂ) * (d.factorial : ℂ)))) *
                (B ^ d * A ^ (a + d - b)) := by rw [hrat, hpowB, hpowA]
        · simp [hbc, Nat.choose_eq_zero_of_lt (by omega : d < b - c)]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum]
      have hv : (∑ c ∈ Finset.range (min a b + 1), a.choose c * d.choose (b - c)) =
          (a + d).choose b := by
        rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ a.choose i * d.choose j),
          ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right a b)))]
        intro c hc hnot; rw [Finset.mem_range] at hc hnot
        rw [Nat.choose_eq_zero_of_lt (by omega : a < c), zero_mul]
      rw [hv]
      have hfa : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfd : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfab : (((a + d - b).factorial : ℂ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hch1 : ((a + d).choose b : ℂ) * (b.factorial : ℂ) * (((a + d - b).factorial : ℂ)) =
          ((a + d).factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hbad
      have hch2 : ((a + d).choose d : ℂ) * (d.factorial : ℂ) * (a.factorial : ℂ) =
          ((a + d).factorial : ℂ) := by
        simpa [Nat.add_sub_cancel] using
          (by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left d a) :
            ((a + d).choose d : ℂ) * (d.factorial : ℂ) * (((a + d - d).factorial : ℂ)) =
              ((a + d).factorial : ℂ))
      have hcoef : ((a + d).choose b : ℂ) *
          ((b.factorial : ℂ) / ((a.factorial : ℂ) * (d.factorial : ℂ))) =
          ((a + d).choose d : ℂ) / (((a + d - b).factorial : ℂ)) := by
        field_simp [hfa, hfd, hfab]; linear_combination hch1.trans hch2.symm
      rw [hcoef]; ring
    · simp only [hbad, ↓reduceIte]
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      rw [Finset.mem_range] at hc; simp [show ¬ b - c ≤ d by omega]
  have hsum_all := hasSum_sum fun c hc ↦ (hsingle c hc).1
  have hnorm_all := summable_sum fun c hc ↦ (hsingle c hc).2
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun d ↦ hvand d ▸ norm_sum_le _ _) hnorm_all, ?_⟩
  rw [← Finset.mul_sum] at hsum_all
  exact hsum_all.congr_fun fun d ↦ (hvand d).symm

/-- Formal action of `expAnnihil B` on a completed Fock vector `f : CompletedFock ι ℂ`. -/
noncomputable def expAnnihilApply {ι : Type*} (B : ι × ℕ+ → ℂ)
    (f : CompletedFock ι ℂ) (α : ι × ℕ+ →₀ ℕ) : ℂ :=
  ∑' δ : ι × ℕ+ →₀ ℕ, annihilCoeff B (α + δ) δ * f (α + δ)

/-- Definitional equality for `EllipticBoson.expAnnihilApply`. -/
theorem expAnnihilApply_def {ι : Type*} (B : ι × ℕ+ → ℂ)
    (f : CompletedFock ι ℂ) (α : ι × ℕ+ →₀ ℕ) :
    expAnnihilApply B f α = ∑' δ : ι × ℕ+ →₀ ℕ, annihilCoeff B (α + δ) δ * f (α + δ) := rfl

/-- Scalar homogeneity of `EllipticBoson.expAnnihilApply`. -/
@[simp, grind =] theorem expAnnihilApply_smul {ι : Type*} (B : ι × ℕ+ → ℂ)
    (c : ℂ) (f : CompletedFock ι ℂ) (α : ι × ℕ+ →₀ ℕ) :
    expAnnihilApply B (c • f) α = c * expAnnihilApply B f α := by
  rw [expAnnihilApply_def, expAnnihilApply_def, ← tsum_mul_left]
  exact tsum_congr fun δ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- On polynomial vectors `toCompleted ι ℂ v`, `expAnnihilApply B` agrees with `expAnnihil B`. -/
theorem expAnnihilApply_toCompleted {ι : Type*} (B : ι × ℕ+ → ℂ)
    (v : MultiFock ι ℂ) (α : ι × ℕ+ →₀ ℕ) :
    expAnnihilApply B (toCompleted ι ℂ v) α = expAnnihil B v α := by
  classical
  have h1 : ∀ β : ι × ℕ+ →₀ ℕ, ∀ c : ℂ,
      expAnnihilApply B (toCompleted ι ℂ (Finsupp.single β c)) α =
      expAnnihil B (Finsupp.single β c) α := fun β c ↦ by
    have hsc : Finsupp.single β c = c • Finsupp.single β (1 : ℂ) := by simp [Finsupp.smul_single]
    rw [expAnnihilApply_def]
    conv_rhs => rw [hsc, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      expAnnihil_single_apply]
    by_cases hαβ : α ≤ β
    · simp only [hαβ, ↓reduceIte]
      rw [tsum_eq_single (β - α)]
      · have hadd : α + (β - α) = β := by
          ext p; have := hαβ p
          simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]; omega
        simp [hadd, mul_comm]
      · intro δ hδ
        have hne : α + δ ≠ β := fun heq ↦ hδ (by
          ext p; have h1 := DFunLike.congr_fun heq p
          simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply] at h1 ⊢; omega)
        rw [toCompleted_apply, Finsupp.single_eq_of_ne hne, mul_zero]
    · simp only [hαβ, ↓reduceIte, mul_zero]
      have hzero_fn : (fun δ : ι × ℕ+ →₀ ℕ ↦
          annihilCoeff B (α + δ) δ *
            toCompleted ι ℂ (Finsupp.single β c) (α + δ)) = fun _ ↦ 0 := by
        ext δ
        have hne : α + δ ≠ β := fun heq ↦ hαβ (heq ▸ le_self_add)
        rw [toCompleted_apply, Finsupp.single_eq_of_ne hne, mul_zero]
      rw [hzero_fn, tsum_zero]
  have hv : v = ∑ β ∈ v.support, Finsupp.single β (v β) := (Finsupp.sum_single v).symm
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [map_sum, map_sum, Finset.sum_apply', expAnnihilApply_def]
  simp only [Finset.sum_apply, Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun β _ ↦ summable_of_ne_finset_zero (s := {β - α}) fun δ hδ ↦ by
    rw [Finset.mem_singleton] at hδ
    by_cases hαβ : α ≤ β
    · have hne : α + δ ≠ β := fun heq ↦ hδ (by
        ext p; have h1 := DFunLike.congr_fun heq p
        simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply] at h1 ⊢; omega)
      rw [toCompleted_apply, Finsupp.single_eq_of_ne hne, mul_zero]
    · have hne : α + δ ≠ β := fun heq ↦ hαβ (heq ▸ le_self_add)
      rw [toCompleted_apply, Finsupp.single_eq_of_ne hne, mul_zero]]
  exact Finset.sum_congr rfl fun β _ ↦ h1 β (v β)

/-- **Analytic Wick contraction / BCH normal-ordering theorem** on a basis state `|β⟩` for
arbitrary absolutely summable mode contractions `Summable (fun p ↦ ‖B p * A p‖)`. -/
theorem expAnnihilApply_expCreate_single {ι : Type*} {A B : ι × ℕ+ → ℂ}
    (hAB : Summable fun p ↦ ‖B p * A p‖) (β α : ι × ℕ+ →₀ ℕ) :
    Summable (fun δ : ι × ℕ+ →₀ ℕ ↦
      ‖annihilCoeff B (α + δ) δ *
        expCreate A (toCompleted ι ℂ (Finsupp.single β 1)) (α + δ)‖) ∧
    expAnnihilApply B (expCreate A (toCompleted ι ℂ (Finsupp.single β 1))) α =
      Complex.exp (∑' p : ι × ℕ+, B p * A p) *
        normalOrderedExp A B (Finsupp.single β 1) α := by
  classical
  set S₀ : Finset (ι × ℕ+) := α.support ∪ β.support
  let Aset : Set (ι × ℕ+) := (S₀ : Set (ι × ℕ+))
  let F : (ι × ℕ+) → ℕ → ℂ := fun p d ↦
    if β p ≤ α p + d then
      ((α p + d).choose d : ℂ) * B p ^ d *
        (A p ^ (α p + d - β p) / (((α p + d - β p).factorial : ℂ)))
    else 0
  have hterm_eq : ∀ δ : ι × ℕ+ →₀ ℕ,
      annihilCoeff B (α + δ) δ *
        expCreate A (toCompleted ι ℂ (Finsupp.single β 1)) (α + δ) =
      (∏ p ∈ S₀, F p (δ p)) *
        ∏ p ∈ δ.support \ S₀, (B p * A p) ^ (δ p) / ((δ p).factorial : ℂ) := fun δ ↦ by
    rw [expCreate_toCompleted_single]
    by_cases hβαδ : β ≤ α + δ
    · simp only [hβαδ, ↓reduceIte]
      have hsub2 : (α + δ - β).support ⊆ S₀ ∪ δ.support := fun p hp ↦ by
        rw [Finsupp.mem_support_iff] at hp
        simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply] at hp
        by_cases hδp : δ p = 0
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finsupp.mem_support_iff.mpr (by omega)))
        · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hδp)
      rw [annihilCoeff_def, createCoeff_eq_prod_div,
        Finset.prod_subset Finset.subset_union_right
          (fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp]; simp),
        Finset.prod_subset hsub2
          (fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp]; simp),
        ← Finset.prod_mul_distrib, ← Finset.union_sdiff_self_eq_union,
        Finset.prod_union Finset.disjoint_sdiff]
      congr 1
      · refine Finset.prod_congr rfl fun p _ ↦ ?_
        have hlep : β p ≤ α p + δ p := hβαδ p
        dsimp only [F]; simp only [hlep, ↓reduceIte]; rfl
      · refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hnot : p ∉ S₀ := (Finset.mem_sdiff.mp hp).2
        have ha0 : α p = 0 :=
          Finsupp.notMem_support_iff.mp fun h ↦ hnot (Finset.mem_union_left _ h)
        have hb0 : β p = 0 :=
          Finsupp.notMem_support_iff.mp fun h ↦ hnot (Finset.mem_union_right _ h)
        simp [ha0, hb0, mul_pow, mul_div_assoc]
    · simp only [hβαδ, ↓reduceIte, mul_zero]; symm; rw [mul_eq_zero]; left
      have ⟨p, hp⟩ : ∃ p, ¬ β p ≤ α p + δ p := by
        by_contra hall; push Not at hall; exact hβαδ fun q ↦ hall q
      have hpβ : β p ≠ 0 := by omega
      exact Finset.prod_eq_zero (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hpβ))
        (by dsimp only [F]; simp [hp])
  let e : ({δ : ι × ℕ+ →₀ ℕ // δ.support ⊆ S₀} × (↑Asetᶜ →₀ ℕ)) ≃ (ι × ℕ+ →₀ ℕ) :=
    { toFun := fun ⟨δ₀, δ₁⟩ ↦ δ₀.1 + Finsupp.mapDomain Subtype.val δ₁
      invFun := fun δ ↦
        ⟨⟨δ.filter (· ∈ S₀), fun p hp ↦ by
            by_contra hnot
            exact Finsupp.mem_support_iff.mp hp (Finsupp.filter_apply_neg _ _ hnot)⟩,
          Finsupp.comapDomain Subtype.val δ Subtype.val_injective.injOn⟩
      left_inv := fun ⟨δ₀, δ₁⟩ ↦ Prod.ext (Subtype.ext <| Finsupp.ext fun p ↦ by
          by_cases hp : p ∈ S₀
          · rw [Finsupp.filter_apply_pos _ _ hp, Finsupp.coe_add, Pi.add_apply]
            have h0 : (Finsupp.mapDomain Subtype.val δ₁) p = 0 :=
              Finsupp.notMem_support_iff.mp fun hmem ↦ by
                rcases Finset.mem_image.mp (Finsupp.mapDomain_support hmem) with ⟨q, _, hqp⟩
                have hqnot : q.1 ∉ S₀ := q.2
                exact hqnot (hqp ▸ hp)
            rw [h0, add_zero]
          · rw [Finsupp.filter_apply_neg _ _ hp]
            exact (Finsupp.notMem_support_iff.mp fun h ↦ hp (δ₀.2 h)).symm)
        (Finsupp.ext fun q ↦ by
          simp only [Finsupp.comapDomain_apply, Finsupp.coe_add, Pi.add_apply,
            Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
          have hqnot : q.1 ∉ S₀ := q.2
          rw [Finsupp.notMem_support_iff.mp fun h ↦ hqnot (δ₀.2 h), zero_add])
      right_inv := fun δ ↦ Finsupp.ext fun p ↦ by
        let δc : ↑Asetᶜ →₀ ℕ := Finsupp.comapDomain Subtype.val δ Subtype.val_injective.injOn
        by_cases hp : p ∈ S₀
        · rw [Finsupp.coe_add, Pi.add_apply, Finsupp.filter_apply_pos _ _ hp]
          have h0 : (Finsupp.mapDomain Subtype.val δc) p = 0 :=
            Finsupp.notMem_support_iff.mp fun hmem ↦ by
              rcases Finset.mem_image.mp (Finsupp.mapDomain_support hmem) with ⟨q, _, hqp⟩
              have hqnot : q.1 ∉ S₀ := q.2
              exact hqnot (hqp ▸ hp)
          rw [h0, add_zero]
        · rw [Finsupp.coe_add, Pi.add_apply, Finsupp.filter_apply_neg _ _ hp, zero_add]
          let q : ↑Asetᶜ := ⟨p, hp⟩
          change (Finsupp.mapDomain Subtype.val δc) q.1 = δ q.1
          rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective,
            Finsupp.comapDomain_apply] }
  obtain ⟨hS₀_sum, hS₀_norm⟩ := hasSum_finsupp_prod_on S₀ F
    fun p _ ↦ (singleMode_wick_hasSum (A p) (B p) (α p) (β p)).1
  obtain ⟨hG_norm, hG_sum⟩ := hasSum_finsupp_exp
    (c := fun q : ↑Asetᶜ ↦ B q.1 * A q.1) (hAB.subtype _)
  have he_term : ∀ x : {δ : ι × ℕ+ →₀ ℕ // δ.support ⊆ S₀} × (↑Asetᶜ →₀ ℕ),
      annihilCoeff B (α + e x) (e x) *
        expCreate A (toCompleted ι ℂ (Finsupp.single β 1)) (α + e x) =
      (∏ p ∈ S₀, F p (x.1.1 p)) *
        ∏ q ∈ x.2.support, (B q.1 * A q.1) ^ (x.2 q) / ((x.2 q).factorial : ℂ) := fun ⟨δ₀, δ₁⟩ ↦ by
    rw [hterm_eq (e ⟨δ₀, δ₁⟩)]; congr 1
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      have h0 : (Finsupp.mapDomain Subtype.val δ₁) p = 0 :=
        Finsupp.notMem_support_iff.mp fun hmem ↦ by
          rcases Finset.mem_image.mp (Finsupp.mapDomain_support hmem) with ⟨q, _, hqp⟩
          have hqnot : q.1 ∉ S₀ := q.2
          exact hqnot (hqp ▸ hp)
      change F p (δ₀.1 p + (Finsupp.mapDomain Subtype.val δ₁) p) = F p (δ₀.1 p)
      rw [h0, add_zero]
    · have hsupp : (e ⟨δ₀, δ₁⟩).support \ S₀ =
          δ₁.support.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext p
        simp only [Finset.mem_sdiff, Finsupp.mem_support_iff, Finset.mem_map,
          Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
        constructor
        · rintro ⟨hne, hnot⟩
          have h0 : δ₀.1 p = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hnot (δ₀.2 h)
          change δ₀.1 p + (Finsupp.mapDomain Subtype.val δ₁) p ≠ 0 at hne
          rw [h0, zero_add] at hne
          let q : ↑Asetᶜ := ⟨p, hnot⟩
          refine ⟨hnot, ?_⟩; change δ₁ q ≠ 0
          rwa [← Finsupp.mapDomain_apply_of_injective Subtype.val_injective δ₁ q]
        · rintro ⟨hnot, hne⟩
          have h0 : δ₀.1 p = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hnot (δ₀.2 h)
          refine ⟨?_, hnot⟩; change δ₀.1 p + (Finsupp.mapDomain Subtype.val δ₁) p ≠ 0
          rw [h0, zero_add]
          let q : ↑Asetᶜ := ⟨p, hnot⟩
          change (Finsupp.mapDomain Subtype.val δ₁) q.1 ≠ 0
          rwa [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
      rw [hsupp, Finset.prod_map]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      have hqnot : q.1 ∉ S₀ := q.2
      have h0 : δ₀.1 q.1 = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hqnot (δ₀.2 h)
      change (B q.1 * A q.1) ^ (δ₀.1 q.1 + (Finsupp.mapDomain Subtype.val δ₁) q.1) /
          (((δ₀.1 q.1 + (Finsupp.mapDomain Subtype.val δ₁) q.1).factorial : ℂ)) = _
      rw [h0, zero_add, Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
  have hnorm_prod : Summable fun x : {δ : ι × ℕ+ →₀ ℕ // δ.support ⊆ S₀} × (↑Asetᶜ →₀ ℕ) ↦
      ‖(∏ p ∈ S₀, F p (x.1.1 p)) *
        ∏ q ∈ x.2.support, (B q.1 * A q.1) ^ (x.2 q) / ((x.2 q).factorial : ℂ)‖ := by
    simpa [norm_mul] using
      hS₀_norm.mul_of_nonneg hG_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  constructor
  · rw [← e.summable_iff]
    exact hnorm_prod.congr fun x ↦ by dsimp [Function.comp]; exact congrArg norm (he_term x).symm
  · rw [expAnnihilApply_def, ← e.tsum_eq]
    simp_rw [he_term]
    rw [← tsum_mul_tsum_of_summable_norm hS₀_norm hG_norm, hS₀_sum.tsum_eq, hG_sum.tsum_eq]
    have hS₀_val : (∏ p ∈ S₀, ∑' d : ℕ, F p d) =
        (∏ p ∈ S₀, Complex.exp (B p * A p)) * normalOrderedExp A B (Finsupp.single β 1) α := by
      rw [normalOrderedExp_single_apply_div, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ ↦
        (singleMode_wick_hasSum (A p) (B p) (α p) (β p)).2.tsum_eq
    rw [hS₀_val, ← Complex.exp_sum, mul_right_comm, ← Complex.exp_add]; congr 2
    have hsplit := hAB.of_norm.tsum_subtype_add_tsum_subtype_compl Aset
    have hfin : (∑' p : Aset, B p.1 * A p.1) = ∑ p ∈ S₀, B p * A p := by
      rw [tsum_fintype, ← Finset.sum_attach S₀]; rfl
    rw [← hfin]; exact hsplit

/-- **Analytic Wick contraction / BCH normal-ordering theorem** on `MultiFock ι ℂ` for arbitrary
absolutely summable mode contractions `Summable (fun p ↦ ‖B p * A p‖)`. -/
theorem expAnnihilApply_expCreate {ι : Type*} {A B : ι × ℕ+ → ℂ}
    (hAB : Summable fun p ↦ ‖B p * A p‖) (v : MultiFock ι ℂ) (α : ι × ℕ+ →₀ ℕ) :
    expAnnihilApply B (expCreate A (toCompleted ι ℂ v)) α =
      Complex.exp (∑' p : ι × ℕ+, B p * A p) * normalOrderedExp A B v α := by
  classical
  have hv : v = ∑ β ∈ v.support, v β • Finsupp.single β (1 : ℂ) := by
    conv_lhs => rw [← Finsupp.sum_single v]
    exact Finset.sum_congr rfl fun β _ ↦ by simp [Finsupp.smul_single]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [map_sum, map_sum, map_sum, Finset.sum_apply, Finset.mul_sum]
  simp only [expAnnihilApply_def, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  have hsum_each : ∀ β ∈ v.support,
      Summable fun δ : ι × ℕ+ →₀ ℕ ↦
        annihilCoeff B (α + δ) δ *
          (v β * expCreate A (toCompleted ι ℂ (Finsupp.single β 1)) (α + δ)) := fun β _ ↦
    ((expAnnihilApply_expCreate_single hAB β α).1.of_norm.mul_left (v β)).congr fun _ ↦ by ring
  rw [Summable.tsum_finsetSum hsum_each]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hpull : (∑' δ : ι × ℕ+ →₀ ℕ,
      annihilCoeff B (α + δ) δ *
        (v β * expCreate A (toCompleted ι ℂ (Finsupp.single β 1)) (α + δ))) =
      v β * expAnnihilApply B (expCreate A (toCompleted ι ℂ (Finsupp.single β 1))) α := by
    rw [expAnnihilApply_def, ← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
  rw [hpull, (expAnnihilApply_expCreate_single hAB β α).2]; ring

/-- Finite-mode specialization of the analytic Wick contraction theorem. -/
theorem expAnnihilApply_expCreate_finset {ι : Type*} (S : Finset (ι × ℕ+))
    {A B : ι × ℕ+ → ℂ} (hsupp : ∀ p ∉ S, B p * A p = 0)
    (v : MultiFock ι ℂ) (α : ι × ℕ+ →₀ ℕ) :
    expAnnihilApply B (expCreate A (toCompleted ι ℂ v)) α =
      Complex.exp (∑ p ∈ S, B p * A p) * normalOrderedExp A B v α := by
  have hAB : Summable fun p ↦ ‖B p * A p‖ :=
    summable_of_ne_finset_zero (s := S) fun p hp ↦ by rw [hsupp p hp, norm_zero]
  rw [expAnnihilApply_expCreate hAB v α, tsum_eq_sum hsupp]

/-- Action of a normal-ordered bosonic exponential `:exp(∑_p (A_p a†_p + B_p a_p)):` on a
completed Fock vector `f : CompletedFock ι ℂ`. -/
noncomputable def normalOrderedExpApply {ι : Type*} (A B : ι × ℕ+ → ℂ)
    (f : CompletedFock ι ℂ) : CompletedFock ι ℂ :=
  expCreate A (expAnnihilApply B f)

/-- Definitional equality for `EllipticBoson.normalOrderedExpApply`. -/
theorem normalOrderedExpApply_def {ι : Type*} (A B : ι × ℕ+ → ℂ) (f : CompletedFock ι ℂ) :
    normalOrderedExpApply A B f = expCreate A (expAnnihilApply B f) := rfl

/-- Pointwise evaluation of `EllipticBoson.normalOrderedExpApply`. -/
@[simp, grind =] theorem normalOrderedExpApply_apply {ι : Type*} (A B : ι × ℕ+ → ℂ)
    (f : CompletedFock ι ℂ) (α : ι × ℕ+ →₀ ℕ) :
    normalOrderedExpApply A B f α = expCreate A (expAnnihilApply B f) α := rfl

/-- Scalar homogeneity of `EllipticBoson.normalOrderedExpApply`. -/
@[simp, grind =] theorem normalOrderedExpApply_smul {ι : Type*} (A B : ι × ℕ+ → ℂ)
    (c : ℂ) (f : CompletedFock ι ℂ) :
    normalOrderedExpApply A B (c • f) = c • normalOrderedExpApply A B f := by
  have h : expAnnihilApply B (c • f) = c • expAnnihilApply B f :=
    funext fun α ↦ expAnnihilApply_smul B c f α
  rw [normalOrderedExpApply_def, h, map_smul, normalOrderedExpApply_def]

/-- On embedded polynomial Fock vectors, `normalOrderedExpApply` agrees with `normalOrderedExp`. -/
@[simp, grind =] theorem normalOrderedExpApply_toCompleted {ι : Type*} (A B : ι × ℕ+ → ℂ)
    (v : MultiFock ι ℂ) :
    normalOrderedExpApply A B (toCompleted ι ℂ v) = normalOrderedExp A B v := by
  have h : expAnnihilApply B (toCompleted ι ℂ v) = toCompleted ι ℂ (expAnnihil B v) :=
    funext fun α ↦ expAnnihilApply_toCompleted B v α
  rw [normalOrderedExpApply_def, h]; rfl

/-- **Pairwise analytic Wick contraction** for the composition of two normal-ordered bosonic
exponentials: `V(A₁, B₁) (V(A₂, B₂) v) = exp(∑' p, B₁ p * A₂ p) • V(A₁ + A₂, B₁ + B₂) v`. -/
theorem normalOrderedExpApply_normalOrderedExp {ι : Type*}
    {A₁ B₁ A₂ B₂ : ι × ℕ+ → ℂ} (hBA : Summable fun p ↦ ‖B₁ p * A₂ p‖)
    (v : MultiFock ι ℂ) :
    normalOrderedExpApply A₁ B₁ (normalOrderedExp A₂ B₂ v) =
      Complex.exp (∑' p : ι × ℕ+, B₁ p * A₂ p) •
        normalOrderedExp (A₁ + A₂) (B₁ + B₂) v := by
  have h1 : expAnnihilApply B₁ (normalOrderedExp A₂ B₂ v) =
      Complex.exp (∑' p : ι × ℕ+, B₁ p * A₂ p) •
        expCreate A₂ (toCompleted ι ℂ ((expAnnihil B₁ * expAnnihil B₂) v)) := by
    ext α
    have hw := expAnnihilApply_expCreate hBA (expAnnihil B₂ v) α
    simpa [normalOrderedExp_def, mul_apply_eq_comp] using hw
  rw [normalOrderedExpApply_def, h1, map_smul]
  congr 1
  ext α
  have hcr := congrFun (congrArg DFunLike.coe (expCreate_add A₁ A₂))
    (toCompleted ι ℂ ((expAnnihil B₁ * expAnnihil B₂) v))
  have hcrα := congrFun hcr α
  rw [normalOrderedExp_apply, expAnnihil_add]
  exact hcrα.symm

/-- Iterated composition of `k` normal-ordered bosonic exponentials acting on `v : MultiFock ι ℂ`.
-/
noncomputable def iterNormalOrderedExp {ι : Type*} :
    {k : ℕ} → (Fin k → ι × ℕ+ → ℂ) → (Fin k → ι × ℕ+ → ℂ) →
      MultiFock ι ℂ → CompletedFock ι ℂ
  | 0, _, _, v => toCompleted ι ℂ v
  | _ + 1, A, B, v =>
    normalOrderedExpApply (A 0) (B 0)
      (iterNormalOrderedExp (fun r ↦ A r.succ) (fun r ↦ B r.succ) v)

/-- The empty product of normal-ordered bosonic exponentials is `toCompleted ι ℂ`. -/
@[simp, grind =] theorem iterNormalOrderedExp_zero {ι : Type*}
    (A B : Fin 0 → ι × ℕ+ → ℂ) (v : MultiFock ι ℂ) :
    iterNormalOrderedExp A B v = toCompleted ι ℂ v := rfl

/-- Recursive unfolding of `EllipticBoson.iterNormalOrderedExp` at `k + 1`. -/
@[simp, grind =] theorem iterNormalOrderedExp_succ {ι : Type*} {k : ℕ}
    (A B : Fin (k + 1) → ι × ℕ+ → ℂ) (v : MultiFock ι ℂ) :
    iterNormalOrderedExp A B v =
      normalOrderedExpApply (A 0) (B 0)
        (iterNormalOrderedExp (fun r ↦ A r.succ) (fun r ↦ B r.succ) v) := rfl

/-- Single-factor evaluation of `EllipticBoson.iterNormalOrderedExp`. -/
theorem iterNormalOrderedExp_one {ι : Type*}
    (A B : Fin 1 → ι × ℕ+ → ℂ) (v : MultiFock ι ℂ) :
    iterNormalOrderedExp A B v = normalOrderedExp (A 0) (B 0) v := by
  rw [iterNormalOrderedExp_succ, iterNormalOrderedExp_zero, normalOrderedExpApply_toCompleted]

/-- **$k$-point analytic Wick contraction theorem**: any product of `k` normal-ordered bosonic
exponentials with pairwise absolutely summable mode contractions reduces to a single normal-ordered
exponential multiplied by the ordered product of all two-point Wick factors
`∏_{r < s} exp(∑' p, B_r(p) A_s(p))`. -/
theorem iterNormalOrderedExp_eq {ι : Type*} {k : ℕ}
    {A B : Fin k → ι × ℕ+ → ℂ}
    (hBA : ∀ r s : Fin k, r < s → Summable fun p ↦ ‖B r p * A s p‖)
    (v : MultiFock ι ℂ) :
    iterNormalOrderedExp A B v =
      (∏ r : Fin k, ∏ s ∈ Finset.Ioi r, Complex.exp (∑' p : ι × ℕ+, B r p * A s p)) •
        normalOrderedExp (∑ r : Fin k, A r) (∑ r : Fin k, B r) v := by
  induction k with
  | zero =>
    simp [normalOrderedExp_zero]
  | succ k ih =>
    have hBA_tail : ∀ r s : Fin k, r < s → Summable fun p ↦ ‖B r.succ p * A s.succ p‖ :=
      fun r s hrs ↦ hBA r.succ s.succ (Fin.succ_lt_succ_iff.mpr hrs)
    have hBA_head : ∀ s : Fin k, Summable fun p ↦ ‖B 0 p * A s.succ p‖ :=
      fun s ↦ hBA 0 s.succ (Fin.succ_pos s)
    have hBA_sum : Summable fun p ↦ ‖B 0 p * (∑ s : Fin k, A s.succ) p‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
        (summable_sum (s := Finset.univ) (f := fun s p ↦ ‖B 0 p * A s.succ p‖)
          fun s _ ↦ hBA_head s)
      rw [Finset.sum_apply, Finset.mul_sum]
      exact norm_sum_le _ _
    rw [iterNormalOrderedExp_succ, ih hBA_tail, normalOrderedExpApply_smul,
      normalOrderedExpApply_normalOrderedExp hBA_sum, smul_smul]
    have htsum_eq : (∑' p : ι × ℕ+, B 0 p * (∑ s : Fin k, A s.succ) p) =
        ∑ s : Fin k, ∑' p : ι × ℕ+, B 0 p * A s.succ p := by
      have hfn : (fun p : ι × ℕ+ ↦ B 0 p * (∑ s : Fin k, A s.succ) p) =
          fun p ↦ ∑ s : Fin k, B 0 p * A s.succ p := funext fun p ↦ by
        rw [Finset.sum_apply, Finset.mul_sum]
      rw [hfn, Summable.tsum_finsetSum fun s _ ↦ (hBA_head s).of_norm]
    have hIoi0 : Finset.Ioi (0 : Fin (k + 1)) =
        Finset.univ.map ⟨Fin.succ, Fin.succ_injective k⟩ := by
      ext s
      simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
        true_and]
      exact ⟨fun h ↦ Fin.exists_succ_eq.mpr (Fin.ne_of_gt h), fun ⟨r, hr⟩ ↦ hr ▸ Fin.succ_pos r⟩
    have hIoi_succ : ∀ r : Fin k, Finset.Ioi r.succ =
        (Finset.Ioi r).map ⟨Fin.succ, Fin.succ_injective k⟩ := fun r ↦ by
      ext s
      simp only [Finset.mem_Ioi, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro h
        obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_gt ((Fin.zero_le r.succ).trans_lt h))
        exact ⟨t, Fin.succ_lt_succ_iff.mp h, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact Fin.succ_lt_succ_iff.mpr ht
    congr 1
    · rw [Fin.prod_univ_succ, hIoi0, Finset.prod_map, htsum_eq, Complex.exp_sum, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [hIoi_succ r, Finset.prod_map]; rfl
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]

end AnalyticWick

section ClavelliShapiroTrace

private theorem sum_range_add_choose_eq (k j : ℕ) :
    ∑ a ∈ Finset.range (k + 1), (a + j).choose j = (k + (j + 1)).choose (j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show k + 1 + j = k + (j + 1) by omega,
      show k + 1 + (j + 1) = (k + (j + 1)) + 1 by omega, add_comm, Nat.choose_succ_succ]

private theorem hasSum_choose_mul_pow {x : ℂ} (hx : ‖x‖ < 1) (j : ℕ) :
    Summable (fun k : ℕ ↦ ‖((k + j).choose j : ℂ) * x ^ k‖) ∧
    HasSum (fun k : ℕ ↦ ((k + j).choose j : ℂ) * x ^ k) (((1 - x) ^ (j + 1))⁻¹) := by
  have hgeom_sum : HasSum (fun k : ℕ ↦ x ^ k) (1 - x)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hx
  have hgeom_norm : Summable (fun k : ℕ ↦ ‖x ^ k‖) := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg x) hx
  induction j with
  | zero =>
    exact ⟨by simpa using hgeom_norm, by simpa using hgeom_sum⟩
  | succ j ih =>
    obtain ⟨ihNorm, ihSum⟩ := ih
    have hnorm_anti := summable_norm_sum_mul_antidiagonal_of_summable_norm ihNorm hgeom_norm
    have hprod_eq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ihNorm hgeom_norm
    have hanti_eq : ∀ k : ℕ,
        (∑ ab ∈ Finset.antidiagonal k,
          (((ab.1 + j).choose j : ℂ) * x ^ ab.1) * x ^ ab.2) =
        ((k + (j + 1)).choose (j + 1) : ℂ) * x ^ k := fun k ↦ by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (((a + j).choose j : ℂ) * x ^ a) * x ^ b)]
      have hterm : ∀ a ∈ Finset.range (k + 1),
          (((a + j).choose j : ℂ) * x ^ a) * x ^ (k - a) =
          ((a + j).choose j : ℂ) * x ^ k := fun a ha ↦ by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum, sum_range_add_choose_eq]
    have hnorm' : Summable (fun k : ℕ ↦ ‖((k + (j + 1)).choose (j + 1) : ℂ) * x ^ k‖) :=
      hnorm_anti.congr fun k ↦ congrArg norm (hanti_eq k)
    refine ⟨hnorm', ?_⟩
    have htsum : (∑' k : ℕ, ((k + (j + 1)).choose (j + 1) : ℂ) * x ^ k) =
        ((1 - x) ^ (j + 2))⁻¹ := by
      have h1 : (∑' k : ℕ, ((k + (j + 1)).choose (j + 1) : ℂ) * x ^ k) =
          ∑' k : ℕ, ∑ ab ∈ Finset.antidiagonal k,
            (((ab.1 + j).choose j : ℂ) * x ^ ab.1) * x ^ ab.2 :=
        tsum_congr fun k ↦ (hanti_eq k).symm
      rw [h1, ← hprod_eq, ihSum.tsum_eq, hgeom_sum.tsum_eq, ← mul_inv, pow_succ (1 - x) (j + 1)]
    rw [← htsum]
    exact hnorm'.of_norm.hasSum

private theorem hasSum_choose_mul_pow_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (j : ℕ) :
    HasSum (fun k : ℕ ↦ ((k + j).choose j : ℝ) * r ^ k) (((1 - r) ^ (j + 1))⁻¹) := by
  have hrc : ‖(r : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  have h := (hasSum_choose_mul_pow hrc j).2
  have hre := Complex.continuous_re.continuousAt.tendsto.comp h
  have hlim : Complex.re (((1 - (r : ℂ)) ^ (j + 1))⁻¹) = ((1 - r) ^ (j + 1))⁻¹ := by
    have hc : (1 - (r : ℂ)) ^ (j + 1) = (((1 - r) ^ (j + 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hlim] at hre
  refine hre.congr fun s ↦ ?_
  change (∑ k ∈ s, ((k + j).choose j : ℂ) * (r : ℂ) ^ k).re =
    ∑ k ∈ s, ((k + j).choose j : ℝ) * r ^ k
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : ((k + j).choose j : ℂ) * (r : ℂ) ^ k =
      ((((k + j).choose j : ℝ) * r ^ k : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hc, Complex.ofReal_re]

/-- **Single-mode Clavelli--Shapiro trace identity**: for `‖x‖ < 1` and any `z : ℂ`,
`∑' n, x^n * ∑_{j ≤ n} C(n, j) z^j / j! = (1 - x)⁻¹ * exp(x * z / (1 - x))`, with absolute
summability. -/
theorem singleMode_bosonicTrace_hasSum {x : ℂ} (hx : ‖x‖ < 1) (z : ℂ) :
    Summable (fun n : ℕ ↦
      ‖x ^ n * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * z ^ j / (j.factorial : ℂ)‖) ∧
    HasSum (fun n : ℕ ↦
      x ^ n * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * z ^ j / (j.factorial : ℂ))
      ((1 - x)⁻¹ * Complex.exp (x * z / (1 - x))) := by
  let T : ℕ × ℕ → ℂ := fun p ↦
    ((x * z) ^ p.1 / (p.1.factorial : ℂ)) * (((p.2 + p.1).choose p.1 : ℂ) * x ^ p.2)
  have hinner_norm : ∀ j : ℕ,
      HasSum (fun k : ℕ ↦ ‖T (j, k)‖)
        ((1 - ‖x‖)⁻¹ * ((‖x‖ * ‖z‖ / (1 - ‖x‖)) ^ j / (j.factorial : ℝ))) := fun j ↦ by
    have hch := hasSum_choose_mul_pow_real (norm_nonneg x) hx j
    have hmul := hch.mul_left ((‖x‖ * ‖z‖) ^ j / (j.factorial : ℝ))
    have hlim : (‖x‖ * ‖z‖) ^ j / (j.factorial : ℝ) * ((1 - ‖x‖) ^ (j + 1))⁻¹ =
        (1 - ‖x‖)⁻¹ * ((‖x‖ * ‖z‖ / (1 - ‖x‖)) ^ j / (j.factorial : ℝ)) := by
      rw [div_pow, pow_succ, mul_inv]; ring
    rw [hlim] at hmul
    exact hmul.congr_fun fun k ↦ by
      simp only [T, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  have houter_norm : HasSum (fun j : ℕ ↦
      (1 - ‖x‖)⁻¹ * ((‖x‖ * ‖z‖ / (1 - ‖x‖)) ^ j / (j.factorial : ℝ)))
      ((1 - ‖x‖)⁻¹ * Real.exp (‖x‖ * ‖z‖ / (1 - ‖x‖))) := by
    have hexp := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (‖x‖ * ‖z‖ / (1 - ‖x‖))
    rw [← Real.exp_eq_exp_ℝ] at hexp
    exact hexp.mul_left (1 - ‖x‖)⁻¹
  have hTnorm : Summable (fun p : ℕ × ℕ ↦ ‖T p‖) :=
    (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun j ↦ (hinner_norm j).summable,
        by simpa [fun j ↦ (hinner_norm j).tsum_eq] using houter_norm.summable⟩
  let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨n, j⟩ ↦ (j.1, n - j.1)
      invFun := fun ⟨j, k⟩ ↦ ⟨k + j, ⟨j, by omega⟩⟩
      left_inv := fun ⟨n, j⟩ ↦ by
        rcases j with ⟨j, hj⟩
        have hsum : n - j + j = n := Nat.sub_add_cancel (Nat.lt_succ_iff.mp hj)
        exact Sigma.ext hsum ((Fin.heq_ext_iff (congrArg (· + 1) hsum)).mpr rfl)
      right_inv := fun ⟨j, k⟩ ↦ Prod.ext rfl (Nat.add_sub_cancel k j) }
  have hfib_sum : ∀ n : ℕ,
      (∑ j : Fin (n + 1), T (e ⟨n, j⟩)) =
      x ^ n * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * z ^ j / (j.factorial : ℂ) := fun n ↦ by
    have heq : (∑ j : Fin (n + 1), T (e ⟨n, j⟩)) =
        ∑ j ∈ Finset.range (n + 1), T (j, n - j) := by
      simpa [e] using Fin.sum_univ_eq_sum_range (fun j ↦ T (j, n - j)) (n + 1)
    rw [heq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [T, Nat.sub_add_cancel hjle, mul_pow]
    have hpow : x ^ j * x ^ (n - j) = x ^ n := by rw [← pow_add, Nat.add_sub_of_le hjle]
    calc
      x ^ j * z ^ j / (j.factorial : ℂ) * ((n.choose j : ℂ) * x ^ (n - j))
          = (x ^ j * x ^ (n - j)) * ((n.choose j : ℂ) * z ^ j / (j.factorial : ℂ)) := by ring
      _ = x ^ n * ((n.choose j : ℂ) * z ^ j / (j.factorial : ℂ)) := by rw [hpow]
  have hsig_norm : Summable (fun q : Σ n : ℕ, Fin (n + 1) ↦ ‖T (e q)‖) :=
    e.summable_iff.mpr hTnorm
  have houter_n_norm : Summable (fun n : ℕ ↦ ∑ j : Fin (n + 1), ‖T (e ⟨n, j⟩)‖) := by
    simpa [tsum_fintype] using hsig_norm.sigma
  have hnorm_goal : Summable (fun n : ℕ ↦
      ‖x ^ n * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * z ^ j / (j.factorial : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ hfib_sum n ▸ norm_sum_le _ _) houter_n_norm
  refine ⟨hnorm_goal, ?_⟩
  have hT_val : (∑' p : ℕ × ℕ, T p) = (1 - x)⁻¹ * Complex.exp (x * z / (1 - x)) := by
    rw [hTnorm.of_norm.tsum_prod]
    have hinner : ∀ j : ℕ,
        (∑' k : ℕ, T (j, k)) = (1 - x)⁻¹ * ((x * z / (1 - x)) ^ j / (j.factorial : ℂ)) := fun j ↦ by
      have hch := (hasSum_choose_mul_pow hx j).2.mul_left ((x * z) ^ j / (j.factorial : ℂ))
      rw [hch.tsum_eq, div_pow, pow_succ, mul_inv]; ring
    simp_rw [hinner, tsum_mul_left]
    congr 1
    have hexp : HasSum (fun j : ℕ ↦ (x * z / (1 - x)) ^ j / (j.factorial : ℂ))
        (Complex.exp (x * z / (1 - x))) := by
      simpa [Complex.exp_eq_exp_ℂ] using
        NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (x * z / (1 - x))
    exact hexp.tsum_eq
  have htsum_eq : (∑' n : ℕ,
      x ^ n * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * z ^ j / (j.factorial : ℂ)) =
      (1 - x)⁻¹ * Complex.exp (x * z / (1 - x)) := by
    rw [← hT_val, ← e.tsum_eq, hsig_norm.of_norm.tsum_sigma]
    exact tsum_congr fun n ↦ by rw [tsum_fintype, hfib_sum n]
  rw [← htsum_eq]
  exact hnorm_goal.of_norm.hasSum

private theorem singleMode_bosonicTrace_tsum_norm_le {x : ℂ} (hx : ‖x‖ < 1) (z : ℂ) :
    (∑' n : ℕ,
      ‖x ^ n * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * z ^ j / (j.factorial : ℂ)‖) ≤
      (1 - ‖x‖)⁻¹ * Real.exp (‖x‖ * ‖z‖ / (1 - ‖x‖)) := by
  have hrc : ‖(‖x‖ : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)] using hx
  have hR := singleMode_bosonicTrace_hasSum hrc (‖z‖ : ℂ)
  have hterm_le : ∀ n : ℕ,
      ‖x ^ n * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * z ^ j / (j.factorial : ℂ)‖ ≤
      ‖(‖x‖ : ℂ) ^ n *
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℂ) * (‖z‖ : ℂ) ^ j / (j.factorial : ℂ)‖ := fun n ↦ by
    have hnonneg : 0 ≤ ‖x‖ ^ n *
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ‖z‖ ^ j / (j.factorial : ℝ) := by
      positivity
    have hcast : ((‖x‖ : ℂ) ^ n *
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * (‖z‖ : ℂ) ^ j / (j.factorial : ℂ)) =
        ((‖x‖ ^ n * ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * ‖z‖ ^ j / (j.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hnonneg, norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg x) n)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    simp [norm_pow]
  have hsum_R : (∑' n : ℕ,
      ‖(‖x‖ : ℂ) ^ n *
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * (‖z‖ : ℂ) ^ j / (j.factorial : ℂ)‖) =
      (1 - ‖x‖)⁻¹ * Real.exp (‖x‖ * ‖z‖ / (1 - ‖x‖)) := by
    have hre := congrArg Complex.re hR.2.tsum_eq
    have hL : Complex.re (∑' n : ℕ,
        (‖x‖ : ℂ) ^ n *
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * (‖z‖ : ℂ) ^ j / (j.factorial : ℂ)) =
        ∑' n : ℕ, ‖(‖x‖ : ℂ) ^ n *
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * (‖z‖ : ℂ) ^ j / (j.factorial : ℂ)‖ := by
      have hcast : (fun n : ℕ ↦
          (‖x‖ : ℂ) ^ n *
            ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * (‖z‖ : ℂ) ^ j / (j.factorial : ℂ)) =
          fun n ↦ (‖(‖x‖ : ℂ) ^ n *
            ∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℂ) * (‖z‖ : ℂ) ^ j / (j.factorial : ℂ)‖ : ℂ) := by
        ext n
        have hnonneg : 0 ≤ ‖x‖ ^ n *
            ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ‖z‖ ^ j / (j.factorial : ℝ) := by
          positivity
        have hc : ((‖x‖ : ℂ) ^ n *
            ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * (‖z‖ : ℂ) ^ j / (j.factorial : ℂ)) =
            ((‖x‖ ^ n * ∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℝ) * ‖z‖ ^ j / (j.factorial : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        rw [hc, Complex.norm_real, Real.norm_of_nonneg hnonneg]
      rw [hcast, ← Complex.ofReal_tsum, Complex.ofReal_re]
    have hRre : Complex.re ((1 - (‖x‖ : ℂ))⁻¹ *
        Complex.exp ((‖x‖ : ℂ) * (‖z‖ : ℂ) / (1 - (‖x‖ : ℂ)))) =
        (1 - ‖x‖)⁻¹ * Real.exp (‖x‖ * ‖z‖ / (1 - ‖x‖)) := by
      have hc : (1 - (‖x‖ : ℂ))⁻¹ * Complex.exp ((‖x‖ : ℂ) * (‖z‖ : ℂ) / (1 - (‖x‖ : ℂ))) =
          (((1 - ‖x‖)⁻¹ * Real.exp (‖x‖ * ‖z‖ / (1 - ‖x‖)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp]
        push_cast; rfl
      rw [hc, Complex.ofReal_re]
    rw [hL, hRre] at hre; exact hre
  rw [← hsum_R]
  exact (singleMode_bosonicTrace_hasSum hx z).1.tsum_le_tsum hterm_le hR.1

/-- The `q`-graded bosonic Fock trace `Tr_{F_ι}(q^{deg} T) = ∑' α, q^{deg α} ⟨α | T | α⟩`
of a linear operator `T : MultiFock ι ℂ →ₗ[ℂ] CompletedFock ι ℂ`. -/
noncomputable def bosonicFockTrace {ι : Type*} (q : ℂ)
    (T : MultiFock ι ℂ →ₗ[ℂ] CompletedFock ι ℂ) : ℂ :=
  ∑' α : ι × ℕ+ →₀ ℕ, q ^ fockDeg α * T (Finsupp.single α 1) α

/-- Definitional equality for `EllipticBoson.bosonicFockTrace`. -/
theorem bosonicFockTrace_def {ι : Type*} (q : ℂ) (T : MultiFock ι ℂ →ₗ[ℂ] CompletedFock ι ℂ) :
    bosonicFockTrace q T = ∑' α : ι × ℕ+ →₀ ℕ, q ^ fockDeg α * T (Finsupp.single α 1) α := rfl

/-- Scalar homogeneity of `EllipticBoson.bosonicFockTrace`. -/
@[simp, grind =] theorem bosonicFockTrace_smul {ι : Type*} (q c : ℂ)
    (T : MultiFock ι ℂ →ₗ[ℂ] CompletedFock ι ℂ) :
    bosonicFockTrace q (c • T) = c * bosonicFockTrace q T := by
  rw [bosonicFockTrace_def, bosonicFockTrace_def, ← tsum_mul_left]
  exact tsum_congr fun α ↦ by
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The degree-`d` diagonal trace `∑' (α : {α // fockDeg α = d}), ⟨α | T | α⟩` of an operator
`T : MultiFock ι ℂ →ₗ[ℂ] CompletedFock ι ℂ`. -/
noncomputable def bosonicDegTrace {ι : Type*} (T : MultiFock ι ℂ →ₗ[ℂ] CompletedFock ι ℂ) (d : ℕ) :
    ℂ :=
  ∑' α : {α : ι × ℕ+ →₀ ℕ // fockDeg α = d}, T (Finsupp.single α.1 1) α.1

/-- Definitional equality for `EllipticBoson.bosonicDegTrace`. -/
theorem bosonicDegTrace_def {ι : Type*} (T : MultiFock ι ℂ →ₗ[ℂ] CompletedFock ι ℂ) (d : ℕ) :
    bosonicDegTrace T d =
      ∑' α : {α : ι × ℕ+ →₀ ℕ // fockDeg α = d}, T (Finsupp.single α.1 1) α.1 := rfl

/-- On finite degree spaces, `bosonicDegTrace` is the finite sum of diagonal matrix entries. -/
theorem bosonicDegTrace_eq_sum {ι : Type*} (T : MultiFock ι ℂ →ₗ[ℂ] CompletedFock ι ℂ) (d : ℕ)
    [Fintype {α : ι × ℕ+ →₀ ℕ // fockDeg α = d}] :
    bosonicDegTrace T d =
      ∑ α : {α : ι × ℕ+ →₀ ℕ // fockDeg α = d}, T (Finsupp.single α.1 1) α.1 :=
  tsum_fintype _

/-- The degree-`d` trace of the identity embedding `toCompleted ι ℂ` equals the dimension
`Nat.card {α // fockDeg α = d}` of `multiFockDeg ι ℂ d`. -/
theorem bosonicDegTrace_toCompleted {ι : Type*} [Finite ι] (d : ℕ) :
    bosonicDegTrace (toCompleted ι ℂ) d =
      (Nat.card {α : ι × ℕ+ →₀ ℕ // fockDeg α = d} : ℂ) := by
  have : Finite {α : ι × ℕ+ →₀ ℕ // fockDeg α = d} := Set.finite_coe_iff.mpr (finite_fockDeg_eq d)
  let _ := Fintype.ofFinite {α : ι × ℕ+ →₀ ℕ // fockDeg α = d}
  rw [bosonicDegTrace_eq_sum]
  simp [Nat.card_eq_fintype_card]

/-- Fiberwise decomposition of the graded bosonic Fock trace into homogeneous degrees:
`bosonicFockTrace q T = ∑' d : ℕ, q ^ d * bosonicDegTrace T d`. -/
theorem bosonicFockTrace_eq_tsum_degTrace {ι : Type*} {q : ℂ}
    {T : MultiFock ι ℂ →ₗ[ℂ] CompletedFock ι ℂ}
    (hT : Summable fun α : ι × ℕ+ →₀ ℕ ↦ ‖q ^ fockDeg α * T (Finsupp.single α 1) α‖) :
    bosonicFockTrace q T = ∑' d : ℕ, q ^ d * bosonicDegTrace T d := by
  let e : (Σ d : ℕ, {α : ι × ℕ+ →₀ ℕ // fockDeg α = d}) ≃ (ι × ℕ+ →₀ ℕ) :=
    Equiv.sigmaFiberEquiv fockDeg
  have hsig : Summable fun p : Σ d : ℕ, {α : ι × ℕ+ →₀ ℕ // fockDeg α = d} ↦
      q ^ fockDeg (e p) * T (Finsupp.single (e p) 1) (e p) :=
    e.summable_iff.mpr hT.of_norm
  rw [bosonicFockTrace_def, ← e.tsum_eq, hsig.tsum_sigma]
  refine tsum_congr fun d ↦ ?_
  rw [bosonicDegTrace_def, ← tsum_mul_left]
  exact tsum_congr fun α ↦ by
    simp only [e, Equiv.sigmaFiberEquiv, Equiv.coe_fn_mk]
    rw [α.2]

/-- The multi-species bosonic partition function `Tr_{F_ι}(q^{deg}) = ∑' α, q^{deg α}`. -/
noncomputable def bosonicPartitionFunction (ι : Type*) (q : ℂ) : ℂ :=
  bosonicFockTrace q (toCompleted ι ℂ)

/-- Definitional equality for `EllipticBoson.bosonicPartitionFunction`. -/
theorem bosonicPartitionFunction_def (ι : Type*) (q : ℂ) :
    bosonicPartitionFunction ι q = bosonicFockTrace q (toCompleted ι ℂ) := rfl

private theorem summable_norm_q_pow_mode {ι : Type*} [Finite ι] {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ι × ℕ+ ↦ ‖q‖ ^ (p.2 : ℕ) := by
  let _ := Fintype.ofFinite ι
  have h1 : Summable fun m : ℕ+ ↦ ‖q‖ ^ (m : ℕ) := by
    let e : ℕ+ ≃ ℕ :=
      { toFun := fun m ↦ (m : ℕ) - 1
        invFun := fun n ↦ ⟨n + 1, Nat.succ_pos n⟩
        left_inv := fun m ↦ Subtype.ext (Nat.sub_add_cancel m.pos)
        right_inv := fun _ ↦ Nat.add_sub_cancel _ 1 }
    rw [← e.symm.summable_iff]
    have hgeom := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖q‖
    exact hgeom.congr fun n ↦ by
      change ‖q‖ * ‖q‖ ^ n = ‖q‖ ^ (n + 1)
      rw [pow_succ']
  exact (summable_prod_of_nonneg (fun _ ↦ pow_nonneg (norm_nonneg q) _)).mpr
    ⟨fun _ ↦ h1, Summable.of_finite⟩

private theorem norm_one_sub_q_pow_ge {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ+) :
    1 - ‖q‖ ≤ ‖1 - q ^ (m : ℕ)‖ := by
  have hpow : ‖q‖ ^ (m : ℕ) ≤ ‖q‖ := by
    simpa [pow_one] using pow_le_pow_of_le_one (norm_nonneg q) hq.le m.pos
  have hrev := norm_sub_norm_le (1 : ℂ) (q ^ (m : ℕ))
  rw [norm_one, norm_pow] at hrev
  linarith

private theorem one_sub_q_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ+) :
    1 - q ^ (m : ℕ) ≠ 0 := fun h ↦ by
  have := norm_one_sub_q_pow_ge hq m
  rw [h, norm_zero] at this
  linarith

private theorem multipliable_inv_one_sub_q_pow {ι : Type*} [Finite ι] {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun p : ι × ℕ+ ↦ (1 - q ^ (p.2 : ℕ))⁻¹) ∧
    (∏' p : ι × ℕ+, (1 - q ^ (p.2 : ℕ))⁻¹) ≠ 0 := by
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hrew : ∀ p : ι × ℕ+, (1 - q ^ (p.2 : ℕ))⁻¹ = 1 + q ^ (p.2 : ℕ) / (1 - q ^ (p.2 : ℕ)) := by
    intro p
    have hne := one_sub_q_pow_ne_zero hq p.2
    field_simp [hne]; ring
  have hsum : Summable fun p : ι × ℕ+ ↦ ‖q ^ (p.2 : ℕ) / (1 - q ^ (p.2 : ℕ))‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      ((summable_norm_q_pow_mode (ι := ι) hq).mul_right (1 - ‖q‖)⁻¹)
    rw [norm_div, norm_pow, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ h1q (norm_one_sub_q_pow_ge hq p.2)) (pow_nonneg (norm_nonneg q) _)
  have hmult : Multipliable fun p : ι × ℕ+ ↦ 1 + q ^ (p.2 : ℕ) / (1 - q ^ (p.2 : ℕ)) :=
    multipliable_one_add_of_summable hsum
  have hne0 : (∏' p : ι × ℕ+, (1 + q ^ (p.2 : ℕ) / (1 - q ^ (p.2 : ℕ)))) ≠ 0 :=
    tprod_one_add_ne_zero_of_summable
      (fun p ↦ by rw [← hrew p]; exact inv_ne_zero (one_sub_q_pow_ne_zero hq p.2)) hsum
  simpa [hrew] using ⟨hmult, hne0⟩

private theorem clavelliShapiro_core {ι : Type*} [Finite ι] {q : ℂ} (hq : ‖q‖ < 1)
    {A B : ι × ℕ+ → ℂ} (hAB : Summable fun p : ι × ℕ+ ↦ ‖q ^ (p.2 : ℕ) * (A p * B p)‖) :
    Summable (fun α : ι × ℕ+ →₀ ℕ ↦
      ‖q ^ fockDeg α * normalOrderedExp A B (Finsupp.single α 1) α‖) ∧
    HasSum (fun α : ι × ℕ+ →₀ ℕ ↦
      q ^ fockDeg α * normalOrderedExp A B (Finsupp.single α 1) α)
      ((∏' p : ι × ℕ+, (1 - q ^ (p.2 : ℕ))⁻¹) *
        Complex.exp (∑' p : ι × ℕ+, q ^ (p.2 : ℕ) * (A p * B p) / (1 - q ^ (p.2 : ℕ)))) := by
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  let G : (ι × ℕ+) → ℕ → ℂ := fun p d ↦
    (q ^ (p.2 : ℕ)) ^ d *
      ∑ j ∈ Finset.range (d + 1), (d.choose j : ℂ) * (A p * B p) ^ j / (j.factorial : ℂ)
  have hq_mode : ∀ p : ι × ℕ+, ‖q ^ (p.2 : ℕ)‖ < 1 := fun p ↦ by
    rw [norm_pow]
    have hle : ‖q‖ ^ (p.2 : ℕ) ≤ ‖q‖ := by
      simpa [pow_one] using pow_le_pow_of_le_one (norm_nonneg q) hq.le p.2.pos
    exact lt_of_le_of_lt hle hq
  have hG0 : ∀ p : ι × ℕ+, G p 0 = 1 := fun p ↦ by simp [G]
  have hmode : ∀ p : ι × ℕ+, Summable fun d : ℕ ↦ ‖G p d‖ := fun p ↦
    (singleMode_bosonicTrace_hasSum (hq_mode p) (A p * B p)).1
  have hmode_val : ∀ p : ι × ℕ+, (∑' d : ℕ, G p d) =
      (1 - q ^ (p.2 : ℕ))⁻¹ * Complex.exp (q ^ (p.2 : ℕ) * (A p * B p) / (1 - q ^ (p.2 : ℕ))) :=
    fun p ↦ (singleMode_bosonicTrace_hasSum (hq_mode p) (A p * B p)).2.tsum_eq
  let u : ι × ℕ+ → ℝ := fun p ↦
    (‖q‖ ^ (p.2 : ℕ) + ‖q ^ (p.2 : ℕ) * (A p * B p)‖) / (1 - ‖q‖)
  have hu_nonneg : ∀ p, 0 ≤ u p := fun p ↦ by dsimp [u]; positivity
  have hu : Summable u :=
    ((summable_norm_q_pow_mode (ι := ι) hq).add hAB).div_const (1 - ‖q‖)
  have hmode_le : ∀ p : ι × ℕ+, (∑' d : ℕ, ‖G p d‖) ≤ Real.exp (u p) := fun p ↦ by
    have hle1 := singleMode_bosonicTrace_tsum_norm_le (hq_mode p) (A p * B p)
    have hrp : ‖q ^ (p.2 : ℕ)‖ = ‖q‖ ^ (p.2 : ℕ) := norm_pow q (p.2 : ℕ)
    have h1rp : 1 - ‖q‖ ≤ 1 - ‖q ^ (p.2 : ℕ)‖ := by
      rw [hrp]; linarith [show ‖q‖ ^ (p.2 : ℕ) ≤ ‖q‖ by
        simpa [pow_one] using pow_le_pow_of_le_one (norm_nonneg q) hq.le p.2.pos]
    have h1rp_pos : 0 < 1 - ‖q ^ (p.2 : ℕ)‖ := lt_of_lt_of_le h1q h1rp
    have hinv_le : (1 - ‖q ^ (p.2 : ℕ)‖)⁻¹ ≤ Real.exp (‖q‖ ^ (p.2 : ℕ) / (1 - ‖q‖)) := by
      have h1 : (1 - ‖q ^ (p.2 : ℕ)‖)⁻¹ = 1 + ‖q ^ (p.2 : ℕ)‖ / (1 - ‖q ^ (p.2 : ℕ)‖) := by
        have hne : 1 - ‖q ^ (p.2 : ℕ)‖ ≠ 0 := ne_of_gt h1rp_pos
        field_simp [hne]; ring
      rw [h1, add_comm 1]
      refine (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr ?_)
      rw [hrp, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ h1q (by rwa [← hrp]))
        (pow_nonneg (norm_nonneg q) _)
    have hexp_le : Real.exp (‖q ^ (p.2 : ℕ)‖ * ‖A p * B p‖ / (1 - ‖q ^ (p.2 : ℕ)‖)) ≤
        Real.exp (‖q ^ (p.2 : ℕ) * (A p * B p)‖ / (1 - ‖q‖)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [← norm_mul, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ h1q h1rp) (norm_nonneg _)
    calc
      ∑' d : ℕ, ‖G p d‖
          ≤ (1 - ‖q ^ (p.2 : ℕ)‖)⁻¹ *
              Real.exp (‖q ^ (p.2 : ℕ)‖ * ‖A p * B p‖ / (1 - ‖q ^ (p.2 : ℕ)‖)) := hle1
      _ ≤ Real.exp (‖q‖ ^ (p.2 : ℕ) / (1 - ‖q‖)) *
            Real.exp (‖q ^ (p.2 : ℕ) * (A p * B p)‖ / (1 - ‖q‖)) :=
          mul_le_mul hinv_le hexp_le (Real.exp_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (u p) := by rw [← Real.exp_add]; congr 1; dsimp [u]; ring
  have hsum_exp_arg : Summable fun p : ι × ℕ+ ↦
      ‖q ^ (p.2 : ℕ) * (A p * B p) / (1 - q ^ (p.2 : ℕ))‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (hAB.mul_right (1 - ‖q‖)⁻¹)
    rw [norm_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ h1q (norm_one_sub_q_pow_ge hq p.2)) (norm_nonneg _)
  have hprod : HasProd (fun p : ι × ℕ+ ↦ ∑' d : ℕ, G p d)
      ((∏' p : ι × ℕ+, (1 - q ^ (p.2 : ℕ))⁻¹) *
        Complex.exp (∑' p : ι × ℕ+, q ^ (p.2 : ℕ) * (A p * B p) / (1 - q ^ (p.2 : ℕ)))) := by
    have hP1 := (multipliable_inv_one_sub_q_pow (ι := ι) hq).1.hasProd
    have hP2 := hsum_exp_arg.of_norm.hasSum.cexp
    simpa [hmode_val] using hP1.mul hP2
  have hmain := hasSum_finsupp_prod_of_hasProd hu hu_nonneg hG0 hmode hmode_le hprod
  have hterm : ∀ α : ι × ℕ+ →₀ ℕ,
      (∏ p ∈ α.support, G p (α p)) =
      q ^ fockDeg α * normalOrderedExp A B (Finsupp.single α 1) α := fun α ↦ by
    rw [normalOrderedExp_single_diag_div, fockDeg_def, Finsupp.sum, Finset.prod_mul_distrib]
    congr 1
    simp_rw [← pow_mul, ← Finset.prod_pow_eq_pow_sum]
  exact ⟨hmain.1.congr fun α ↦ congrArg norm (hterm α), hmain.2.congr_fun fun α ↦ (hterm α).symm⟩

/-- **Euler product representation** of the multi-species bosonic partition function on the open
unit disk `‖q‖ < 1`. -/
theorem hasProd_bosonicPartitionFunction {ι : Type*} [Finite ι] {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun p : ι × ℕ+ ↦ (1 - q ^ (p.2 : ℕ))⁻¹) (bosonicPartitionFunction ι q) := by
  have hAB : Summable fun p : ι × ℕ+ ↦
      ‖q ^ (p.2 : ℕ) * ((0 : ι × ℕ+ → ℂ) p * (0 : ι × ℕ+ → ℂ) p)‖ := by
    simp
  have hcore := clavelliShapiro_core (ι := ι) hq hAB
  have hval : bosonicPartitionFunction ι q = ∏' p : ι × ℕ+, (1 - q ^ (p.2 : ℕ))⁻¹ := by
    rw [bosonicPartitionFunction_def, bosonicFockTrace_def]
    simpa [normalOrderedExp_zero] using hcore.2.tsum_eq
  rw [hval]
  exact (multipliable_inv_one_sub_q_pow (ι := ι) hq).1.hasProd

/-- Explicit `tprod` formula `bosonicPartitionFunction ι q = ∏' p, (1 - q^{p.2})⁻¹`. -/
theorem bosonicPartitionFunction_eq_tprod {ι : Type*} [Finite ι] {q : ℂ} (hq : ‖q‖ < 1) :
    bosonicPartitionFunction ι q = ∏' p : ι × ℕ+, (1 - q ^ (p.2 : ℕ))⁻¹ :=
  (hasProd_bosonicPartitionFunction hq).tprod_eq.symm

/-- For every finite species type `ι` and `‖q‖ < 1`, the bosonic partition function is nonzero. -/
theorem bosonicPartitionFunction_ne_zero {ι : Type*} [Finite ι] {q : ℂ} (hq : ‖q‖ < 1) :
    bosonicPartitionFunction ι q ≠ 0 := by
  rw [bosonicPartitionFunction_eq_tprod hq]
  exact (multipliable_inv_one_sub_q_pow (ι := ι) hq).2

/-- **Clavelli--Shapiro graded bosonic Fock trace formula**: for any finite species type `ι`,
`‖q‖ < 1`, and mode parameters `A, B : ι × ℕ+ → ℂ` with `Summable (fun p ↦ ‖q^{p.2} A_p B_p‖)`,
the `q`-graded Fock trace of `:exp(∑_p (A_p a†_p + B_p a_p)):` converges absolutely and equals
`bosonicPartitionFunction ι q * exp(∑' p, q^{p.2} A_p B_p / (1 - q^{p.2}))`. -/
theorem bosonicFockTrace_normalOrderedExp {ι : Type*} [Finite ι] {q : ℂ} (hq : ‖q‖ < 1)
    {A B : ι × ℕ+ → ℂ} (hAB : Summable fun p : ι × ℕ+ ↦ ‖q ^ (p.2 : ℕ) * (A p * B p)‖) :
    Summable (fun α : ι × ℕ+ →₀ ℕ ↦
      ‖q ^ fockDeg α * normalOrderedExp A B (Finsupp.single α 1) α‖) ∧
    bosonicFockTrace q (normalOrderedExp A B) =
      bosonicPartitionFunction ι q *
        Complex.exp (∑' p : ι × ℕ+, q ^ (p.2 : ℕ) * (A p * B p) / (1 - q ^ (p.2 : ℕ))) := by
  obtain ⟨hnorm, hsum⟩ := clavelliShapiro_core (ι := ι) hq hAB
  refine ⟨hnorm, ?_⟩
  rw [bosonicFockTrace_def, hsum.tsum_eq, bosonicPartitionFunction_eq_tprod hq]

/-- **$k$-point Clavelli--Shapiro graded bosonic Fock trace formula**: combining `k`-point Wick
contraction with the Clavelli--Shapiro trace identity evaluates the `q`-graded trace of a product
of `k` normal-ordered bosonic exponentials as the product of the bosonic partition function, the
ordered pairwise Wick prefactor, and the Clavelli--Shapiro trace exponential. -/
theorem bosonicFockTrace_iterNormalOrderedExp {ι : Type*} [Finite ι] {q : ℂ} (hq : ‖q‖ < 1)
    {k : ℕ} {A B : Fin k → ι × ℕ+ → ℂ}
    (hBA : ∀ r s : Fin k, r < s → Summable fun p ↦ ‖B r p * A s p‖)
    (hqAB : ∀ r s : Fin k, Summable fun p : ι × ℕ+ ↦ ‖q ^ (p.2 : ℕ) * (A r p * B s p)‖) :
    (∑' α : ι × ℕ+ →₀ ℕ,
        q ^ fockDeg α * iterNormalOrderedExp A B (Finsupp.single α 1) α) =
      bosonicPartitionFunction ι q *
        (∏ r : Fin k, ∏ s ∈ Finset.Ioi r, Complex.exp (∑' p : ι × ℕ+, B r p * A s p)) *
        Complex.exp (∑' p : ι × ℕ+,
          q ^ (p.2 : ℕ) * ((∑ r : Fin k, A r p) * (∑ s : Fin k, B s p)) /
            (1 - q ^ (p.2 : ℕ))) := by
  have hsumAB : Summable fun p : ι × ℕ+ ↦
      ‖q ^ (p.2 : ℕ) * ((∑ r : Fin k, A r) p * (∑ s : Fin k, B s) p)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (summable_sum (s := Finset.univ)
        (f := fun s p ↦ ∑ r : Fin k, ‖q ^ (p.2 : ℕ) * (A r p * B s p)‖)
        fun s _ ↦ summable_sum (s := Finset.univ) (f := fun r p ↦ ‖q ^ (p.2 : ℕ) * (A r p * B s p)‖)
          fun r _ ↦ hqAB r s)
    simp only [Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ norm_sum_le _ _)
  have hcs := (bosonicFockTrace_normalOrderedExp (ι := ι) hq hsumAB).2
  set W : ℂ := ∏ r : Fin k, ∏ s ∈ Finset.Ioi r, Complex.exp (∑' p : ι × ℕ+, B r p * A s p)
  have hterm : ∀ α : ι × ℕ+ →₀ ℕ,
      q ^ fockDeg α * iterNormalOrderedExp A B (Finsupp.single α 1) α =
      W * (q ^ fockDeg α *
        normalOrderedExp (∑ r : Fin k, A r) (∑ s : Fin k, B s) (Finsupp.single α 1) α) := by
    intro α
    have hw := congrFun (iterNormalOrderedExp_eq hBA (Finsupp.single α 1)) α
    simp only [Pi.smul_apply, smul_eq_mul] at hw
    rw [hw]; ring
  simp_rw [hterm, tsum_mul_left]
  rw [← bosonicFockTrace_def, hcs]
  have harg : (∑' p : ι × ℕ+,
      q ^ (p.2 : ℕ) * ((∑ r : Fin k, A r) p * (∑ s : Fin k, B s) p) / (1 - q ^ (p.2 : ℕ))) =
      ∑' p : ι × ℕ+,
        q ^ (p.2 : ℕ) * ((∑ r : Fin k, A r p) * (∑ s : Fin k, B s p)) / (1 - q ^ (p.2 : ℕ)) :=
    tsum_congr fun p ↦ by simp [Finset.sum_apply]
  rw [harg]; ring

end ClavelliShapiroTrace

section Witnesses

/-- Nontriviality witness for the rank-1 complex bosonic Fock space. -/
theorem nontrivial_multiFock_rank1 : Nontrivial (MultiFock (Fin 1) ℂ) :=
  ⟨⟨vacuum (Fin 1) ℂ, 0, vacuum_ne_zero (Fin 1) ℂ⟩⟩

/-- Nontriviality witness for the rank-2 complex bosonic Fock space. -/
theorem nontrivial_multiFock_rank2 : Nontrivial (MultiFock (Fin 2) ℂ) :=
  ⟨⟨vacuum (Fin 2) ℂ, 0, vacuum_ne_zero (Fin 2) ℂ⟩⟩

/-- Noncommutativity witness on the rank-2 complex bosonic Fock space. -/
theorem witness_rank2_noncomm_and_comm :
    annihilOp (ι := Fin 2) (𝕜 := ℂ) 0 1 * createOp 0 1 ≠
      createOp 0 1 * annihilOp 0 1 ∧
    annihilOp (ι := Fin 2) (𝕜 := ℂ) 0 1 * createOp 1 1 =
      createOp 1 1 * annihilOp 0 1 := by
  refine ⟨fun h ↦ ?_, sub_eq_zero.mp (annihilOp_createOp_commutator_of_ne (by decide))⟩
  have h1 := annihilOp_createOp_commutator_same (ι := Fin 2) (𝕜 := ℂ) 0 1
  rw [h, sub_self] at h1
  exact vacuum_ne_zero (Fin 2) ℂ (by simpa using DFunLike.congr_fun h1.symm (vacuum (Fin 2) ℂ))

/-- Explicit Wick contraction witness on the rank-1 complex Fock space. -/
theorem witness_wick_contraction :
    let A : Fin 1 × ℕ+ → ℂ := fun p ↦ if p = (0, 1) then 1 else 0
    expAnnihilApply A (expCreate A (toCompleted (Fin 1) ℂ (vacuum (Fin 1) ℂ))) 0 =
      Complex.exp 1 ∧ Complex.exp (1 : ℂ) ≠ 1 := by
  dsimp only
  set A : Fin 1 × ℕ+ → ℂ := fun p ↦ if p = (0, 1) then 1 else 0
  have hsupp : ∀ p ∉ ({(0, 1)} : Finset (Fin 1 × ℕ+)), A p * A p = 0 := fun p hp ↦ by
    rw [Finset.mem_singleton] at hp; simp [A, hp]
  have hwick := expAnnihilApply_expCreate_finset ({(0, 1)} : Finset (Fin 1 × ℕ+)) hsupp
    (vacuum (Fin 1) ℂ) 0
  have hnorm : normalOrderedExp A A (vacuum (Fin 1) ℂ) 0 = 1 := by
    rw [normalOrderedExp_apply, expAnnihil_vacuum]
    simp [expCreate_apply, subMultiIndices_zero]
  refine ⟨by simpa [A, hnorm] using hwick, fun h ↦ ?_⟩
  have hn := congrArg norm h
  rw [Complex.norm_exp, Complex.one_re, norm_one] at hn
  have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  linarith

/-- Noncommutativity witness for the Frenkel--Kac twisted lattice group algebra on `ℤ × ℤ`. -/
theorem witness_twistedLattice_noncomm :
    let B : (ℤ × ℤ) →+ (ℤ × ℤ) →+ ℤ :=
      { toFun := fun x ↦
          { toFun := fun y ↦ x.1 * y.2
            map_zero' := by simp
            map_add' := fun _ _ ↦ by dsimp; ring }
        map_zero' := by ext ⟨_, _⟩; simp
        map_add' := fun _ _ ↦ by ext ⟨_, _⟩; dsimp; ring }
    let ε := signCocycle (𝕜 := ℂ) B
    latticeGen ε (1, 0) * latticeGen ε (0, 1) = -(latticeGen ε (0, 1) * latticeGen ε (1, 0)) ∧
    latticeGen ε (1, 0) * latticeGen ε (0, 1) ≠ latticeGen ε (0, 1) * latticeGen ε (1, 0) := by
  dsimp only
  set B : (ℤ × ℤ) →+ (ℤ × ℤ) →+ ℤ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ x.1 * y.2
          map_zero' := by simp
          map_add' := fun _ _ ↦ by dsimp; ring }
      map_zero' := by ext ⟨_, _⟩; simp
      map_add' := fun _ _ ↦ by ext ⟨_, _⟩; dsimp; ring }
  set ε := signCocycle (𝕜 := ℂ) B
  have hbr : latticeGen ε (1, 0) * latticeGen ε (0, 1) =
      -(latticeGen ε (0, 1) * latticeGen ε (1, 0)) := by
    rw [latticeGen_braiding, commutatorFactor_signCocycle]
    have hval : B (1, 0) (0, 1) - B (0, 1) (1, 0) = 1 := by simp [B]
    rw [hval, zpow_one, Units.val_neg, Units.val_one, neg_one_smul]
  refine ⟨hbr, fun hcomm ↦ ?_⟩
  have hzero : latticeGen ε (0, 1) * latticeGen ε (1, 0) = 0 := by
    have h2 : (2 : ℂ) • (latticeGen ε (0, 1) * latticeGen ε (1, 0)) = 0 := by
      rw [two_smul, ← add_neg_cancel (latticeGen ε (0, 1) * latticeGen ε (1, 0)), ← hbr, hcomm]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [latticeGen_mul] at hzero
  exact (isUnit_latticeGen ε ((0, 1) + (1, 0))).ne_zero
    ((smul_eq_zero.mp hzero).resolve_left (Units.ne_zero _))

/-- Negative witness showing that not every unit-valued pairing on `ℤ` satisfies
`EllipticBoson.IsLatticeCocycle`. -/
theorem witness_not_isLatticeCocycle :
    ¬ IsLatticeCocycle (fun (_ _ : ℤ) ↦ (-1 : ℂˣ)) := by
  intro h
  have h0 : (-1 : ℂˣ) = 1 := h.zero_left 0
  have hval := congrArg Units.val h0
  norm_num at hval

/-- Explicit nontrivial Clavelli--Shapiro trace witness on `Fin 1` at `q = 1 / 2`. -/
theorem witness_clavelliShapiro_trace :
    let A : Fin 1 × ℕ+ → ℂ := fun p ↦ if p = (0, 1) then 1 else 0
    bosonicFockTrace (1 / 2 : ℂ) (normalOrderedExp A A) =
      bosonicPartitionFunction (Fin 1) (1 / 2 : ℂ) * Complex.exp 1 ∧
    bosonicPartitionFunction (Fin 1) (1 / 2 : ℂ) ≠ 0 ∧
    bosonicFockTrace (1 / 2 : ℂ) (normalOrderedExp A A) ≠
      bosonicPartitionFunction (Fin 1) (1 / 2 : ℂ) := by
  dsimp only
  set A : Fin 1 × ℕ+ → ℂ := fun p ↦ if p = (0, 1) then 1 else 0
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hsupp : ∀ p : Fin 1 × ℕ+, p ≠ (0, 1) → (1 / 2 : ℂ) ^ (p.2 : ℕ) * (A p * A p) = 0 := by
    intro p hp; simp [A, hp]
  have hAB : Summable fun p : Fin 1 × ℕ+ ↦ ‖(1 / 2 : ℂ) ^ (p.2 : ℕ) * (A p * A p)‖ :=
    summable_of_ne_finset_zero (s := {(0, 1)}) fun p hp ↦ by
      rw [Finset.mem_singleton] at hp; rw [hsupp p hp, norm_zero]
  have hcs := (bosonicFockTrace_normalOrderedExp (ι := Fin 1) hq hAB).2
  have htsum : (∑' p : Fin 1 × ℕ+,
      (1 / 2 : ℂ) ^ (p.2 : ℕ) * (A p * A p) / (1 - (1 / 2 : ℂ) ^ (p.2 : ℕ))) = 1 := by
    rw [tsum_eq_single ((0, 1) : Fin 1 × ℕ+)]
    · simp only [A, ↓reduceIte, PNat.val_ofNat, pow_one, mul_one]; norm_num
    · intro p hp; rw [hsupp p hp, zero_div]
  rw [htsum] at hcs
  have hpart : bosonicPartitionFunction (Fin 1) (1 / 2 : ℂ) ≠ 0 :=
    bosonicPartitionFunction_ne_zero hq
  refine ⟨hcs, hpart, fun heq ↦ ?_⟩
  rw [hcs] at heq
  have hexp1 : Complex.exp (1 : ℂ) = 1 := mul_left_cancel₀ hpart (by simpa using heq)
  have hn := congrArg norm hexp1
  rw [Complex.norm_exp, Complex.one_re, norm_one] at hn
  have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  linarith

end Witnesses

end EllipticBoson
