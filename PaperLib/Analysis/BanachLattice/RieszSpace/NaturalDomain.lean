module

public import PaperLib.Analysis.BanachLattice.RieszSpace.ConditionalExpectation
public import PaperLib.Analysis.BanachLattice.RieszSpace.ExtendedContinuousCalculus
public import PaperLib.Analysis.BanachLattice.RieszSpace.UniversalCompletion

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Natural Domain and Unique Extension of a Conditional Expectation

This module constructs the canonical natural domain `L¹(F)`
(`PaperLib.RieszSpace.condExpDomain e F`) inside the universal completion `Eᵘ`
(`PaperLib.RieszSpace.UniversalCompletion E`) of a Dedekind-complete real Riesz space `E` with weak
order unit `e`, extends any conditional expectation `F : E →ₗ[ℝ] E` uniquely to
`PaperLib.RieszSpace.condExpExt` on `L¹(F)`, and establishes Dedekind completeness and lateral
completeness of the extended range `R(F̂)`.

## Main declarations

- `PaperLib.RieszSpace.condExpPosDomain`, `PaperLib.RieszSpace.condExpPosExtFun`
- `PaperLib.RieszSpace.condExpDomain`, `PaperLib.RieszSpace.condExpExtFun`,
  `PaperLib.RieszSpace.condExpExt`, `PaperLib.RieszSpace.condExpExtTriple`,
  `PaperLib.RieszSpace.condExpPosDomain_sSup_of_disjoint_bdd`
- `PaperLib.RieszSpace.condExpRange`, `PaperLib.RieszSpace.condExpRange_sSup_mem`,
  `PaperLib.RieszSpace.condExpRange_sInf_mem`,
  `PaperLib.RieszSpace.condExpRange_sSup_mem_of_disjoint`
-/

public section

namespace PaperLib.RieszSpace

open Set

universe u

section Helpers

private lemma posPart_smul_of_nonneg {A : Type*} [AddCommGroup A] [Lattice A]
    [Module ℝ A] [PosSMulMono ℝ A] {r : ℝ} (hr : 0 ≤ r) (z : A) :
    (r • z)⁺ = r • z⁺ := by
  change (r • z) ⊔ 0 = r • (z ⊔ 0)
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp
  · refine le_antisymm (sup_le (smul_le_smul_of_nonneg_left le_sup_left hr)
      (by have h0 : r • (0 : A) ≤ r • (z ⊔ 0) := smul_le_smul_of_nonneg_left le_sup_right hr
          rwa [smul_zero] at h0)) ?_
    have hinv : 0 ≤ r⁻¹ := (inv_pos.mpr hrpos).le
    have h1 : z ⊔ 0 ≤ r⁻¹ • ((r • z) ⊔ 0) := by
      refine sup_le ?_ (smul_nonneg hinv le_sup_right)
      have h := smul_le_smul_of_nonneg_left (le_sup_left : r • z ≤ (r • z) ⊔ 0) hinv
      rwa [smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul] at h
    have h2 := smul_le_smul_of_nonneg_left h1 hr
    rwa [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul] at h2

private lemma abs_smul_universalCompletion {E : Type u} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
    (c : ℝ) (a : UniversalCompletion E) : |c • a| = |c| • |a| := by
  have hc_pos : ∀ {r : ℝ}, 0 ≤ r → ∀ (x : UniversalCompletion E), |r • x| = r • |x| := by
    intro r hr x
    change (r • x) ⊔ (-(r • x)) = r • (x ⊔ (-x))
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · simp
    · refine le_antisymm (sup_le (smul_le_smul_of_nonneg_left le_sup_left hr)
        (by rw [← smul_neg]; exact smul_le_smul_of_nonneg_left le_sup_right hr)) ?_
      have hinv : 0 ≤ r⁻¹ := (inv_pos.mpr hrpos).le
      have h1 : x ⊔ (-x) ≤ r⁻¹ • ((r • x) ⊔ (-(r • x))) := by
        refine sup_le ?_ ?_
        · have h := smul_le_smul_of_nonneg_left
            (le_sup_left : r • x ≤ (r • x) ⊔ (-(r • x))) hinv
          rwa [smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul] at h
        · have h := smul_le_smul_of_nonneg_left
            (le_sup_right : -(r • x) ≤ (r • x) ⊔ (-(r • x))) hinv
          rw [smul_neg, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul] at h
          exact h
      have h2 := smul_le_smul_of_nonneg_left h1 hr
      rwa [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul] at h2
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]; exact hc_pos hc a
  · rw [abs_of_nonpos hc, show c • a = (-c) • (-a) by rw [smul_neg, neg_smul, neg_neg],
      hc_pos (neg_nonneg.mpr hc) (-a), abs_neg]

private lemma lattice_sub_inf_eq_posPart_sub {A : Type*} [AddCommGroup A] [Lattice A]
    [IsOrderedAddMonoid A] (a b : A) : a - (a ⊓ b) = (a - b)⁺ := by
  rw [sub_eq_add_neg, neg_inf, add_sup, add_neg_cancel, ← sub_eq_add_neg, posPart_def, sup_comm]

private lemma sum_finset_eq_sup'_of_disjoint {A : Type*} [AddCommGroup A] [Lattice A]
    [IsOrderedAddMonoid A] {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → A)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ⊓ f j = 0) :
    ∑ i ∈ s, f i = s.sup' hs f := by
  revert hf0 hdisj
  refine Finset.Nonempty.cons_induction (fun a _ _ ↦ by simp) ?_ hs
  · intro a s' ha hs' ih hf0 hdisj
    have hf0' : ∀ i ∈ s', 0 ≤ f i := fun i hi ↦ hf0 i (Finset.mem_cons_of_mem hi)
    have hdisj' : ∀ i ∈ s', ∀ j ∈ s', i ≠ j → f i ⊓ f j = 0 :=
      fun i hi j hj hij ↦ hdisj i (Finset.mem_cons_of_mem hi) j (Finset.mem_cons_of_mem hj) hij
    rw [Finset.sum_cons, Finset.sup'_cons hs' f, ih hf0' hdisj']
    have hfa0 : 0 ≤ f a := hf0 a (Finset.mem_cons_self a s')
    have hsup_disj : f a ⊓ s'.sup' hs' f = 0 := by
      refine le_antisymm ?_ (le_inf hfa0 (Finset.le_sup'_of_le _ hs'.choose_spec
        (hf0' _ hs'.choose_spec)))
      have hsub : f a ⊓ s'.sup' hs' f ≤ ∑ j ∈ s', (f a ⊓ f j) := by
        clear ih hdisj' hdisj hf0
        revert hf0'
        refine Finset.Nonempty.cons_induction (fun b _ ↦ by simp) ?_ hs'
        · intro b t hb ht ih' hf0''
          have hfa_b : 0 ≤ f b := hf0'' b (Finset.mem_cons_self b t)
          have ht_nonneg : 0 ≤ t.sup' ht f :=
            Finset.le_sup'_of_le _ ht.choose_spec
              (hf0'' _ (Finset.mem_cons_of_mem ht.choose_spec))
          have hjoin : f b ⊔ t.sup' ht f ≤ f b + t.sup' ht f :=
            sup_le (le_add_of_nonneg_right ht_nonneg) (le_add_of_nonneg_left hfa_b)
          have hstep := (inf_le_inf_left (f a) hjoin).trans
            (inf_add_le_add_inf hfa0 hfa_b ht_nonneg)
          rw [Finset.sup'_cons ht f, Finset.sum_cons]
          exact hstep.trans (add_le_add le_rfl
            (ih' (fun i hi ↦ hf0'' i (Finset.mem_cons_of_mem hi))))
      refine hsub.trans_eq (Finset.sum_eq_zero fun j hj ↦ ?_)
      exact hdisj a (Finset.mem_cons_self a s') j (Finset.mem_cons_of_mem hj)
        (fun heq ↦ ha (heq ▸ hj))
    have hadd := inf_add_sup (f a) (s'.sup' hs' f)
    rw [hsup_disj, zero_add] at hadd
    exact hadd.symm

section EmbeddingHelpers

variable {E : Type u} [AddCommGroup E] [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E] {e : E} [IsWeakUnit e]
  {F : E →ₗ[ℝ] E}

private lemma exists_embed_inf_le {x : E} (hx : 0 ≤ x) {z : UniversalCompletion E}
    (hz : 0 ≤ z) :
    ∃ u : E, 0 ≤ u ∧ u ≤ x ∧ universalEmbedding e u = universalEmbedding e x ⊓ z := by
  have hx0 : 0 ≤ universalEmbedding e x := by
    rw [← map_zero (universalEmbedding e), universalEmbedding_le_iff e]; exact hx
  have h0 : 0 ≤ universalEmbedding e x ⊓ z := le_inf hx0 hz
  have habs : |universalEmbedding e x ⊓ z| ≤ universalEmbedding e x := by
    rw [abs_of_nonneg h0]; exact inf_le_left
  obtain ⟨u, hu⟩ := mem_range_universalEmbedding_of_abs_le e habs
  have hu0 : 0 ≤ u := by rw [← universalEmbedding_le_iff e, map_zero, hu]; exact h0
  have hux : u ≤ x := by rw [← universalEmbedding_le_iff e, hu]; exact inf_le_left
  exact ⟨u, hu0, hux, hu⟩

private lemma embed_isLUB_of_directedOn (hF : IsConditionalExpectation e F)
    {U : Set E} (hUne : U.Nonempty) (hUdir : DirectedOn (· ≤ ·) U) (hUbdd : BddAbove U)
    {x : E} (hUemb : IsLUB (universalEmbedding e '' U) (universalEmbedding e x)) :
    IsLUB ((fun u ↦ universalEmbedding e (F u)) '' U) (universalEmbedding e (F x)) := by
  have hlub_s := universalEmbedding_isLUB e (isLUB_csSup hUne hUbdd)
  have hs_eq : sSup U = x := universalEmbedding_injective e (hlub_s.unique hUemb)
  have hlub_U : IsLUB U x := hs_eq ▸ isLUB_csSup hUne hUbdd
  have hlub_FU := hF.isLUB_of_directedOn hUne hUdir hlub_U
  have hlub_embFU := universalEmbedding_isLUB e hlub_FU
  simpa only [Set.image_image] using hlub_embFU

private lemma embed_seq_isLUB_of_monotone (hF : IsConditionalExpectation e F)
    {c : ℕ → E} (hc_mono : Monotone c) {x : E} (hc_le : ∀ n : ℕ, c n ≤ x)
    (hc_emb : IsLUB (Set.range fun n : ℕ ↦ universalEmbedding e (c n))
      (universalEmbedding e x)) :
    IsLUB (Set.range fun n : ℕ ↦ universalEmbedding e (F (c n)))
      (universalEmbedding e (F x)) := by
  have hUdir : DirectedOn (· ≤ ·) (Set.range c) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨c (max m n), ⟨max m n, rfl⟩, hc_mono (le_max_left m n), hc_mono (le_max_right m n)⟩
  have hUbdd : BddAbove (Set.range c) := ⟨x, by rintro _ ⟨n, rfl⟩; exact hc_le n⟩
  have himg1 : universalEmbedding e '' Set.range c =
      Set.range fun n : ℕ ↦ universalEmbedding e (c n) := by
    ext z; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  have himg2 : (fun u ↦ universalEmbedding e (F u)) '' Set.range c =
      Set.range fun n : ℕ ↦ universalEmbedding e (F (c n)) := by
    ext z; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  rw [← himg2]
  exact embed_isLUB_of_directedOn hF (Set.range_nonempty c) hUdir hUbdd (himg1 ▸ hc_emb)

end EmbeddingHelpers

end Helpers

section PositiveDomain

variable {E : Type u} [AddCommGroup E] [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]

/-- Positive natural domain `L¹(F)₊` of `F` in `UniversalCompletion E`. -/
def condExpPosDomain (e : E) [IsWeakUnit e] (F : E →ₗ[ℝ] E) : Set (UniversalCompletion E) :=
  {y : UniversalCompletion E |
    0 ≤ y ∧
      BddAbove {w : UniversalCompletion E |
        ∃ x : E, 0 ≤ x ∧ universalEmbedding e x ≤ y ∧ universalEmbedding e (F x) = w}}

/-- Canonical supremum extension `F̂(y)` of `F` on `Eᵘ₊`. -/
noncomputable def condExpPosExtFun (e : E) [IsWeakUnit e] (F : E →ₗ[ℝ] E)
    (y : UniversalCompletion E) : UniversalCompletion E :=
  sSup {w : UniversalCompletion E |
    ∃ x : E, 0 ≤ x ∧ universalEmbedding e x ≤ y ∧ universalEmbedding e (F x) = w}

section PositiveDomainAPI

variable {e : E} [IsWeakUnit e] {F : E →ₗ[ℝ] E}

/-- Membership characterization for `condExpPosDomain`. -/
theorem mem_condExpPosDomain {y : UniversalCompletion E} :
    y ∈ condExpPosDomain e F ↔
      0 ≤ y ∧
        BddAbove {w : UniversalCompletion E |
          ∃ x : E, 0 ≤ x ∧ universalEmbedding e x ≤ y ∧ universalEmbedding e (F x) = w} := by
  unfold condExpPosDomain; rfl

private lemma zero_mem_posApprox {y : UniversalCompletion E} (hy : 0 ≤ y) :
    (0 : UniversalCompletion E) ∈ {w : UniversalCompletion E |
      ∃ x : E, 0 ≤ x ∧ universalEmbedding e x ≤ y ∧ universalEmbedding e (F x) = w} :=
  ⟨0, le_rfl, (map_zero (universalEmbedding e)).symm ▸ hy, by simp⟩

/-- `0` belongs to `condExpPosDomain e F`. -/
theorem condExpPosDomain_zero : (0 : UniversalCompletion E) ∈ condExpPosDomain e F := by
  refine mem_condExpPosDomain.mpr ⟨le_rfl, ⟨0, ?_⟩⟩
  rintro _ ⟨x, hx0, hxy, rfl⟩
  rw [← map_zero (universalEmbedding e), universalEmbedding_le_iff e] at hxy
  rw [le_antisymm hxy hx0, map_zero, map_zero]

/-- `condExpPosDomain e F` is downward closed on nonnegative elements. -/
theorem condExpPosDomain_of_nonneg_le {y z : UniversalCompletion E} (hy : 0 ≤ y) (hyz : y ≤ z)
    (hz : z ∈ condExpPosDomain e F) : y ∈ condExpPosDomain e F := by
  obtain ⟨_, b, hb⟩ := mem_condExpPosDomain.mp hz
  exact mem_condExpPosDomain.mpr ⟨hy, ⟨b, fun _ ⟨x, hx0, hxy, hxw⟩ ↦
    hb ⟨x, hx0, hxy.trans hyz, hxw⟩⟩⟩

/-- Every nonnegative element of `E` embeds into `condExpPosDomain e F`. -/
theorem condExpPosDomain_universalEmbedding (hF : IsConditionalExpectation e F)
    {x : E} (hx : 0 ≤ x) :
    universalEmbedding e x ∈ condExpPosDomain e F := by
  refine mem_condExpPosDomain.mpr ⟨(map_zero (universalEmbedding e) ▸
    (universalEmbedding_le_iff e).mpr hx), ⟨universalEmbedding e (F x), ?_⟩⟩
  rintro _ ⟨u, _, hux, rfl⟩
  rw [universalEmbedding_le_iff e] at hux ⊢
  exact hF.mono hux

/-- Definitional unfolding of `condExpPosExtFun`. -/
theorem condExpPosExtFun_def (y : UniversalCompletion E) :
    condExpPosExtFun e F y =
      sSup {w : UniversalCompletion E |
        ∃ x : E, 0 ≤ x ∧ universalEmbedding e x ≤ y ∧ universalEmbedding e (F x) = w} := by
  unfold condExpPosExtFun; rfl

/-- Compatibility of `condExpPosExtFun` with `universalEmbedding e` on the positive cone of `E`. -/
theorem condExpPosExtFun_universalEmbedding (hF : IsConditionalExpectation e F)
    {x : E} (hx : 0 ≤ x) :
    condExpPosExtFun e F (universalEmbedding e x) = universalEmbedding e (F x) := by
  rw [condExpPosExtFun_def]
  refine IsLUB.csSup_eq ?_ ⟨universalEmbedding e (F x), ⟨x, hx, le_rfl, rfl⟩⟩
  refine ⟨?_, fun _ hw ↦ hw ⟨x, hx, le_rfl, rfl⟩⟩
  rintro _ ⟨u, _, hux, rfl⟩
  rw [universalEmbedding_le_iff e] at hux ⊢
  exact hF.mono hux

/-- `condExpPosExtFun e F 0 = 0`. -/
theorem condExpPosExtFun_zero (hF : IsConditionalExpectation e F) :
    condExpPosExtFun e F 0 = 0 := by
  simpa using condExpPosExtFun_universalEmbedding hF (le_rfl : (0 : E) ≤ 0)

/-- `condExpPosExtFun e F 1 = 1`. -/
theorem condExpPosExtFun_unit (hF : IsConditionalExpectation e F) :
    condExpPosExtFun e F 1 = 1 := by
  simpa [universalEmbedding_unit e, hF.map_unit] using
    condExpPosExtFun_universalEmbedding hF (IsWeakUnit.nonneg (e := e))

/-- Monotonicity of `condExpPosExtFun` on `condExpPosDomain e F`. -/
theorem condExpPosExtFun_mono {y z : UniversalCompletion E} (hy : 0 ≤ y) (hyz : y ≤ z)
    (hz : z ∈ condExpPosDomain e F) :
    condExpPosExtFun e F y ≤ condExpPosExtFun e F z := by
  rw [condExpPosExtFun_def, condExpPosExtFun_def]
  obtain ⟨_, hzbdd⟩ := mem_condExpPosDomain.mp hz
  refine csSup_le ⟨0, zero_mem_posApprox hy⟩ ?_
  rintro _ ⟨x, hx0, hxy, rfl⟩
  exact le_csSup hzbdd ⟨x, hx0, hxy.trans hyz, rfl⟩

/-- Nonnegativity of `condExpPosExtFun` on `condExpPosDomain e F`. -/
theorem condExpPosExtFun_nonneg {y : UniversalCompletion E} (hyD : y ∈ condExpPosDomain e F) :
    0 ≤ condExpPosExtFun e F y := by
  obtain ⟨hy0, hbdd⟩ := mem_condExpPosDomain.mp hyD
  rw [condExpPosExtFun_def]
  exact le_csSup hbdd (zero_mem_posApprox hy0)

private lemma riesz_decomp_universalEmbedding {y₁ y₂ : UniversalCompletion E}
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) {x : E} (hx : 0 ≤ x)
    (hle : universalEmbedding e x ≤ y₁ + y₂) :
    ∃ x₁ x₂ : E, 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ x = x₁ + x₂ ∧
      universalEmbedding e x₁ ≤ y₁ ∧ universalEmbedding e x₂ ≤ y₂ := by
  obtain ⟨x₁, hx₁0, hx₁x, hx₁_eq⟩ := exists_embed_inf_le (e := e) hx hy₁
  refine ⟨x₁, x - x₁, hx₁0, sub_nonneg.mpr hx₁x, (add_sub_cancel x₁ x).symm,
    hx₁_eq ▸ inf_le_right, ?_⟩
  rw [map_sub, hx₁_eq, lattice_sub_inf_eq_posPart_sub]
  exact sup_le (sub_le_iff_le_add'.mpr hle) hy₂

/-- Positive cone closure under addition for `condExpPosDomain`. -/
theorem condExpPosDomain_add {y₁ y₂ : UniversalCompletion E} (hy₁ : y₁ ∈ condExpPosDomain e F)
    (hy₂ : y₂ ∈ condExpPosDomain e F) : y₁ + y₂ ∈ condExpPosDomain e F := by
  obtain ⟨hy₁0, hbdd₁⟩ := mem_condExpPosDomain.mp hy₁
  obtain ⟨hy₂0, hbdd₂⟩ := mem_condExpPosDomain.mp hy₂
  refine mem_condExpPosDomain.mpr ⟨add_nonneg hy₁0 hy₂0,
    ⟨condExpPosExtFun e F y₁ + condExpPosExtFun e F y₂, ?_⟩⟩
  rintro _ ⟨x, hx0, hxy, rfl⟩
  obtain ⟨x₁, x₂, hx₁0, hx₂0, rfl, h₁, h₂⟩ :=
    riesz_decomp_universalEmbedding hy₁0 hy₂0 hx0 hxy
  rw [map_add, map_add]
  exact add_le_add (by rw [condExpPosExtFun_def]; exact le_csSup hbdd₁ ⟨x₁, hx₁0, h₁, rfl⟩)
    (by rw [condExpPosExtFun_def]; exact le_csSup hbdd₂ ⟨x₂, hx₂0, h₂, rfl⟩)

/-- Additivity of `condExpPosExtFun` on `condExpPosDomain`. -/
theorem condExpPosExtFun_add
    {y₁ y₂ : UniversalCompletion E} (hy₁ : y₁ ∈ condExpPosDomain e F)
    (hy₂ : y₂ ∈ condExpPosDomain e F) :
    condExpPosExtFun e F (y₁ + y₂) =
      condExpPosExtFun e F y₁ + condExpPosExtFun e F y₂ := by
  obtain ⟨hy₁0, hbdd₁⟩ := mem_condExpPosDomain.mp hy₁
  obtain ⟨hy₂0, hbdd₂⟩ := mem_condExpPosDomain.mp hy₂
  obtain ⟨_, hbdd₁₂⟩ := mem_condExpPosDomain.mp (condExpPosDomain_add hy₁ hy₂)
  refine le_antisymm ?_ ?_
  · rw [condExpPosExtFun_def]
    refine csSup_le ⟨0, zero_mem_posApprox (add_nonneg hy₁0 hy₂0)⟩ ?_
    rintro _ ⟨x, hx0, hxy, rfl⟩
    obtain ⟨x₁, x₂, hx₁0, hx₂0, rfl, h₁, h₂⟩ :=
      riesz_decomp_universalEmbedding hy₁0 hy₂0 hx0 hxy
    rw [map_add, map_add]
    exact add_le_add (le_csSup hbdd₁ ⟨x₁, hx₁0, h₁, rfl⟩)
      (le_csSup hbdd₂ ⟨x₂, hx₂0, h₂, rfl⟩)
  · rw [condExpPosExtFun_def, condExpPosExtFun_def,
      csSup_add_eq ⟨0, zero_mem_posApprox hy₁0⟩ hbdd₁]
    refine csSup_le (Set.Nonempty.image _ ⟨0, zero_mem_posApprox hy₁0⟩) ?_
    rintro _ ⟨_, ⟨x₁, hx₁0, h₁, rfl⟩, rfl⟩
    dsimp only
    rw [add_csSup_eq ⟨0, zero_mem_posApprox hy₂0⟩ hbdd₂]
    refine csSup_le (Set.Nonempty.image _ ⟨0, zero_mem_posApprox hy₂0⟩) ?_
    rintro _ ⟨_, ⟨x₂, hx₂0, h₂, rfl⟩, rfl⟩
    dsimp only
    rw [condExpPosExtFun_def, ← map_add, ← map_add]
    refine le_csSup hbdd₁₂ ⟨x₁ + x₂, add_nonneg hx₁0 hx₂0, ?_, rfl⟩
    rw [map_add]; exact add_le_add h₁ h₂

/-- Closure of `condExpPosDomain` under nonnegative real scalar multiplication. -/
theorem condExpPosDomain_smul {c : ℝ} (hc : 0 ≤ c) {y : UniversalCompletion E}
    (hy : y ∈ condExpPosDomain e F) : c • y ∈ condExpPosDomain e F := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simpa using condExpPosDomain_zero
  · obtain ⟨hy0, b, hb⟩ := mem_condExpPosDomain.mp hy
    refine mem_condExpPosDomain.mpr ⟨smul_nonneg hc hy0, ⟨c • b, ?_⟩⟩
    rintro _ ⟨x, hx0, hxy, rfl⟩
    have hsm : universalEmbedding e (c⁻¹ • x) ≤ y := by
      have h1 := smul_le_smul_of_nonneg_left hxy (inv_pos.mpr hcpos).le
      rwa [smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul, ← map_smul] at h1
    have hbnd := hb ⟨c⁻¹ • x, smul_nonneg (inv_pos.mpr hcpos).le hx0, hsm, rfl⟩
    have hmul := smul_le_smul_of_nonneg_left hbnd hc
    rwa [← map_smul, ← map_smul, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul] at hmul

/-- Positive homogeneity of `condExpPosExtFun` on `condExpPosDomain`. -/
theorem condExpPosExtFun_smul (hF : IsConditionalExpectation e F)
    {c : ℝ} (hc : 0 ≤ c) {y : UniversalCompletion E} (hy : y ∈ condExpPosDomain e F) :
    condExpPosExtFun e F (c • y) = c • condExpPosExtFun e F y := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [condExpPosExtFun_zero hF]
  · obtain ⟨hy0, hbdd⟩ := mem_condExpPosDomain.mp hy
    obtain ⟨_, hcbdd⟩ := mem_condExpPosDomain.mp (condExpPosDomain_smul hc hy)
    refine le_antisymm ?_ ?_
    · rw [condExpPosExtFun_def]
      refine csSup_le ⟨0, zero_mem_posApprox (smul_nonneg hc hy0)⟩ ?_
      rintro _ ⟨x, hx0, hxy, rfl⟩
      have hsm : universalEmbedding e (c⁻¹ • x) ≤ y := by
        have h1 := smul_le_smul_of_nonneg_left hxy (inv_pos.mpr hcpos).le
        rwa [smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul, ← map_smul] at h1
      have hle : universalEmbedding e (F (c⁻¹ • x)) ≤ condExpPosExtFun e F y := by
        rw [condExpPosExtFun_def]
        exact le_csSup hbdd ⟨c⁻¹ • x, smul_nonneg (inv_pos.mpr hcpos).le hx0, hsm, rfl⟩
      have hmul := smul_le_smul_of_nonneg_left hle hc
      rwa [← map_smul, ← map_smul, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul] at hmul
    · rw [condExpPosExtFun_def, smul_csSup_of_nonneg ⟨0, zero_mem_posApprox hy0⟩ hbdd hc]
      refine csSup_le (Set.Nonempty.image _ ⟨0, zero_mem_posApprox hy0⟩) ?_
      rintro _ ⟨_, ⟨x, hx0, hxy, rfl⟩, rfl⟩
      dsimp only
      rw [condExpPosExtFun_def, ← map_smul, ← map_smul]
      exact le_csSup hcbdd ⟨c • x, smul_nonneg hc hx0,
        by rw [map_smul]; exact smul_le_smul_of_nonneg_left hxy hc, rfl⟩

/-- Truncation representation of `condExpPosExtFun e F y`. -/
theorem condExpPosExtFun_isLUB_of_truncate (hF : IsConditionalExpectation e F)
    {y : UniversalCompletion E} (hy : y ∈ condExpPosDomain e F) (a : ℕ → E)
    (ha : ∀ n : ℕ, universalEmbedding e (a n) = y ⊓ (n : ℝ) • (1 : UniversalCompletion E)) :
    IsLUB (Set.range fun n : ℕ ↦ universalEmbedding e (F (a n))) (condExpPosExtFun e F y) := by
  obtain ⟨hy0, hbdd⟩ := mem_condExpPosDomain.mp hy
  have ha0 : ∀ n : ℕ, 0 ≤ a n := fun n ↦ by
    rw [← universalEmbedding_le_iff e, map_zero, ha n]
    exact le_inf hy0 (smul_nonneg (Nat.cast_nonneg n) zero_le_one)
  refine ⟨by rintro _ ⟨n, rfl⟩; rw [condExpPosExtFun_def]
             exact le_csSup hbdd ⟨a n, ha0 n, (ha n) ▸ inf_le_left, rfl⟩,
    fun w hw ↦ ?_⟩
  rw [condExpPosExtFun_def]
  refine csSup_le ⟨0, zero_mem_posApprox hy0⟩ ?_
  rintro _ ⟨x, hx0, hxy, rfl⟩
  let b : ℕ → E := fun n ↦ x ⊓ a n
  have hb_mono : Monotone b := fun m n hmn ↦ inf_le_inf_left x (by
    rw [← universalEmbedding_le_iff e, ha m, ha n]
    exact inf_le_inf_left y (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr hmn) zero_le_one))
  have hb_eq : ∀ n : ℕ, universalEmbedding e (b n) =
      universalEmbedding e x ⊓ (n : ℝ) • (1 : UniversalCompletion E) := fun n ↦ by
    rw [universalEmbedding_inf, ha n, ← inf_assoc, inf_eq_left.mpr hxy]
  have hx_emb0 : 0 ≤ universalEmbedding e x := by
    rw [← map_zero (universalEmbedding e), universalEmbedding_le_iff e]; exact hx0
  have hlub_emb := embed_seq_isLUB_of_monotone hF hb_mono (fun _ ↦ inf_le_left)
    (by simpa only [hb_eq] using extendedContinuous_isLUB_truncate_nat hx_emb0)
  refine hlub_emb.2 ?_
  rintro _ ⟨n, rfl⟩
  exact ((universalEmbedding_le_iff e).mpr (hF.mono inf_le_right)).trans (hw ⟨n, rfl⟩)

private lemma choose_truncate_seq {y : UniversalCompletion E} (hy0 : 0 ≤ y) :
    ∃ a : ℕ → E,
      ∀ n : ℕ, universalEmbedding e (a n) = y ⊓ (n : ℝ) • (1 : UniversalCompletion E) :=
  Classical.axiomOfChoice fun n ↦ truncate_mem_range_universalEmbedding e hy0 n

private lemma condExpPosExtFun_self_bound (hF : IsConditionalExpectation e F)
    {y : UniversalCompletion E} (hy : y ∈ condExpPosDomain e F) :
    ∀ u : E, 0 ≤ u → universalEmbedding e u ≤ condExpPosExtFun e F y →
      universalEmbedding e (F u) ≤ condExpPosExtFun e F y := by
  obtain ⟨hy0, _⟩ := mem_condExpPosDomain.mp hy
  obtain ⟨a, ha⟩ := choose_truncate_seq (e := e) hy0
  have hlub := condExpPosExtFun_isLUB_of_truncate hF hy a ha
  have ha_mono : Monotone a := fun m n hmn ↦ by
    rw [← universalEmbedding_le_iff e, ha m, ha n]
    exact inf_le_inf_left y (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr hmn) zero_le_one)
  intro u _ huw
  let c : ℕ → E := fun n ↦ u ⊓ F (a n)
  have hc_mono : Monotone c := fun m n hmn ↦ inf_le_inf_left u (hF.mono (ha_mono hmn))
  have hc_emb : ∀ n : ℕ, universalEmbedding e (c n) =
      universalEmbedding e u ⊓ universalEmbedding e (F (a n)) := fun n ↦
    universalEmbedding_inf e u (F (a n))
  have hlub_inf := isLUB_image_inf_left hlub (universalEmbedding e u)
  rw [inf_eq_left.mpr huw] at hlub_inf
  have himg1 : (universalEmbedding e u ⊓ ·) ''
      (Set.range fun n : ℕ ↦ universalEmbedding e (F (a n))) =
      Set.range fun n : ℕ ↦ universalEmbedding e (c n) := by
    ext z; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, hc_emb]
  have hlub_Fc := embed_seq_isLUB_of_monotone hF hc_mono (fun _ ↦ inf_le_left) (himg1 ▸ hlub_inf)
  refine hlub_Fc.2 ?_
  rintro _ ⟨n, rfl⟩
  have hFc_le : F (c n) ≤ F (a n) := (hF.mono inf_le_right).trans_eq (hF.idem (a n))
  exact ((universalEmbedding_le_iff e).mpr hFc_le).trans (hlub.1 ⟨n, rfl⟩)

/-- `condExpPosExtFun e F y` lies in `condExpPosDomain e F` whenever `y ∈ condExpPosDomain e F`. -/
theorem condExpPosExtFun_mem_posDomain (hF : IsConditionalExpectation e F)
    {y : UniversalCompletion E} (hy : y ∈ condExpPosDomain e F) :
    condExpPosExtFun e F y ∈ condExpPosDomain e F :=
  mem_condExpPosDomain.mpr ⟨condExpPosExtFun_nonneg hy, ⟨condExpPosExtFun e F y, by
    rintro _ ⟨u, hu0, huw, rfl⟩; exact condExpPosExtFun_self_bound hF hy u hu0 huw⟩⟩

/-- Idempotence of `condExpPosExtFun` on `condExpPosDomain`. -/
theorem condExpPosExtFun_idem (hF : IsConditionalExpectation e F)
    {y : UniversalCompletion E} (hy : y ∈ condExpPosDomain e F) :
    condExpPosExtFun e F (condExpPosExtFun e F y) = condExpPosExtFun e F y := by
  obtain ⟨hy0, _⟩ := mem_condExpPosDomain.mp hy
  obtain ⟨a, ha⟩ := choose_truncate_seq (e := e) hy0
  have hlub := condExpPosExtFun_isLUB_of_truncate hF hy a ha
  obtain ⟨hw0, hwbdd⟩ := mem_condExpPosDomain.mp (condExpPosExtFun_mem_posDomain hF hy)
  refine le_antisymm ?_ (hlub.2 ?_)
  · rw [condExpPosExtFun_def]
    refine csSup_le ⟨0, zero_mem_posApprox hw0⟩ ?_
    rintro _ ⟨u, hu0, huw, rfl⟩
    exact condExpPosExtFun_self_bound hF hy u hu0 huw
  · rintro _ ⟨n, rfl⟩
    have ha0 : 0 ≤ a n := by
      rw [← universalEmbedding_le_iff e, map_zero, ha n]
      exact le_inf hy0 (smul_nonneg (Nat.cast_nonneg n) zero_le_one)
    rw [condExpPosExtFun_def]
    calc universalEmbedding e (F (a n))
        = universalEmbedding e (F (F (a n))) := by rw [hF.idem (a n)]
      _ ≤ sSup {v : UniversalCompletion E | ∃ x : E, 0 ≤ x ∧
            universalEmbedding e x ≤ condExpPosExtFun e F y ∧ universalEmbedding e (F x) = v} :=
          le_csSup hwbdd ⟨F (a n), hF.map_nonneg ha0, hlub.1 ⟨n, rfl⟩, rfl⟩

/-- Order-continuity of `condExpPosExtFun`: preserves suprema of nonempty upward-directed sets in
`condExpPosDomain`. -/
theorem condExpPosExtFun_isLUB_of_directedOn (hF : IsConditionalExpectation e F)
    {S : Set (UniversalCompletion E)} (hSne : S.Nonempty) (hSD : S ⊆ condExpPosDomain e F)
    (hdir : DirectedOn (· ≤ ·) S) {y : UniversalCompletion E}
    (hyD : y ∈ condExpPosDomain e F) (hy : IsLUB S y) :
    IsLUB (condExpPosExtFun e F '' S) (condExpPosExtFun e F y) := by
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact condExpPosExtFun_mono (mem_condExpPosDomain.mp (hSD hz)).1 (hy.1 hz) hyD
  obtain ⟨hy0, _⟩ := mem_condExpPosDomain.mp hyD
  rw [condExpPosExtFun_def]
  refine csSup_le ⟨0, zero_mem_posApprox hy0⟩ ?_
  rintro _ ⟨x, hx0, hxy, rfl⟩
  let U : Set E :=
    {u : E | 0 ≤ u ∧ ∃ z ∈ S, universalEmbedding e u = universalEmbedding e x ⊓ z}
  have hUne : U.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hSne
    obtain ⟨u₀, hu₀0, _, hu₀⟩ :=
      exists_embed_inf_le (e := e) hx0 (mem_condExpPosDomain.mp (hSD hz₀)).1
    exact ⟨u₀, hu₀0, z₀, hz₀, hu₀⟩
  have hUdir : DirectedOn (· ≤ ·) U := fun u₁ ⟨_, z₁, hz₁, hu₁⟩ u₂ ⟨_, z₂, hz₂, hu₂⟩ ↦ by
    obtain ⟨z₃, hz₃, hz₁₃, hz₂₃⟩ := hdir z₁ hz₁ z₂ hz₂
    obtain ⟨u₃, hu₃0, _, hu₃⟩ :=
      exists_embed_inf_le (e := e) hx0 (mem_condExpPosDomain.mp (hSD hz₃)).1
    refine ⟨u₃, ⟨hu₃0, z₃, hz₃, hu₃⟩, ?_, ?_⟩
    · dsimp only; rw [← universalEmbedding_le_iff e, hu₁, hu₃]; exact inf_le_inf_left _ hz₁₃
    · dsimp only; rw [← universalEmbedding_le_iff e, hu₂, hu₃]; exact inf_le_inf_left _ hz₂₃
  have hUbdd : BddAbove U := ⟨x, fun u ⟨_, _, _, hu⟩ ↦ by
    rw [← universalEmbedding_le_iff e, hu]; exact inf_le_left⟩
  have himg_U : universalEmbedding e '' U = (universalEmbedding e x ⊓ ·) '' S := by
    ext v
    constructor
    · rintro ⟨u, ⟨_, z, hz, hu⟩, rfl⟩; exact ⟨z, hz, hu.symm⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨u, hu0, _, hu⟩ :=
        exists_embed_inf_le (e := e) hx0 (mem_condExpPosDomain.mp (hSD hz)).1
      exact ⟨u, ⟨hu0, z, hz, hu⟩, hu⟩
  have hlub_inf := isLUB_image_inf_left hy (universalEmbedding e x)
  rw [inf_eq_left.mpr hxy, ← himg_U] at hlub_inf
  refine (embed_isLUB_of_directedOn hF hUne hUdir hUbdd hlub_inf).2 ?_
  rintro _ ⟨u, ⟨hu0, z, hz, hu⟩, rfl⟩
  have hFu_le : universalEmbedding e (F u) ≤ condExpPosExtFun e F z := by
    rw [condExpPosExtFun_def]
    exact le_csSup (mem_condExpPosDomain.mp (hSD hz)).2 ⟨u, hu0, hu ▸ inf_le_right, rfl⟩
  exact hFu_le.trans (hw ⟨z, hz, rfl⟩)

/-- Strict positivity on `condExpPosDomain`: `condExpPosExtFun e F y = 0` forces `y = 0`. -/
theorem condExpPosExtFun_eq_zero_of_eq_zero (hF : IsConditionalExpectation e F)
    {y : UniversalCompletion E} (hy : y ∈ condExpPosDomain e F)
    (hy0_eq : condExpPosExtFun e F y = 0) : y = 0 := by
  obtain ⟨hy0, _⟩ := mem_condExpPosDomain.mp hy
  obtain ⟨a, ha⟩ := choose_truncate_seq (e := e) hy0
  have hlub := condExpPosExtFun_isLUB_of_truncate hF hy a ha
  rw [hy0_eq] at hlub
  refine le_antisymm ((extendedContinuous_isLUB_truncate_nat hy0).2 ?_) hy0
  rintro _ ⟨n, rfl⟩
  have han0 : 0 ≤ a n := by
    rw [← universalEmbedding_le_iff e, map_zero, ha n]
    exact le_inf hy0 (smul_nonneg (Nat.cast_nonneg n) zero_le_one)
  have hFan0 : 0 ≤ universalEmbedding e (F (a n)) := by
    rw [← map_zero (universalEmbedding e), universalEmbedding_le_iff e]
    exact hF.map_nonneg han0
  have hFan_eq0 : universalEmbedding e (F (a n)) = 0 :=
    le_antisymm (hlub.1 ⟨n, rfl⟩) hFan0
  rw [← map_zero (universalEmbedding e)] at hFan_eq0
  have han_eq0 : a n = 0 := hF.eq_zero_of_nonneg_map_eq_zero han0
    (universalEmbedding_injective e hFan_eq0)
  dsimp only
  rw [← ha n, han_eq0, map_zero]

end PositiveDomainAPI

end PositiveDomain

section SignedDomainAndExtension

variable {E : Type u} [AddCommGroup E] [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]

/-- The natural domain `L¹(F)` of `F`, realized as a solid order ideal in
`UniversalCompletion E`. -/
noncomputable def condExpDomain (e : E) [IsWeakUnit e] (F : E →ₗ[ℝ] E) :
    OrderIdeal (UniversalCompletion E) where
  carrier := {y : UniversalCompletion E | |y| ∈ condExpPosDomain e F}
  zero_mem' := by simpa only [Set.mem_ofPred_eq, abs_zero] using condExpPosDomain_zero
  add_mem' {a b} ha hb :=
    condExpPosDomain_of_nonneg_le (abs_nonneg _) (abs_add_le a b) (condExpPosDomain_add ha hb)
  smul_mem' c {a} ha := by
    rw [Set.mem_ofPred_eq, abs_smul_universalCompletion]
    exact condExpPosDomain_smul (abs_nonneg c) ha
  solid' _ _ hxy hy := condExpPosDomain_of_nonneg_le (abs_nonneg _) hxy hy

/-- Signed extension `F̂(y) = condExpPosExtFun e F y⁺ - condExpPosExtFun e F y⁻`. -/
noncomputable def condExpExtFun (e : E) [IsWeakUnit e] (F : E →ₗ[ℝ] E)
    (y : UniversalCompletion E) : UniversalCompletion E :=
  condExpPosExtFun e F y⁺ - condExpPosExtFun e F y⁻

section SignedDomainAPI

variable {e : E} [IsWeakUnit e] {F : E →ₗ[ℝ] E}

private lemma isWeakUnit_one_universalCompletion :
    IsWeakUnit (1 : UniversalCompletion E) := by
  refine (isWeakUnit_iff _).mpr ⟨zero_le_one, fun x hx ↦ ?_⟩
  refine ExtendedContinuous.ext_on_dense x.dense_finiteLocus fun ω _ ↦ ?_
  have hmin : (|x| ⊓ (1 : UniversalCompletion E)) ω = 0 := by
    rw [hx, ExtendedContinuous.zero_apply]
  rw [ExtendedContinuous.inf_apply, ExtendedContinuous.one_apply] at hmin
  have hzero_abs : |x| ω = 0 := by
    rcases min_cases (|x| ω) (1 : EReal) with ⟨hl, _⟩ | ⟨hr, _⟩
    · exact hl.symm.trans hmin
    · exact False.elim (one_ne_zero (hr.symm.trans hmin))
  have hax : |x| ω = x ω ⊔ (-x ω) := rfl
  have hnx : -x ω ≤ 0 := le_sup_right.trans_eq (hax.symm.trans hzero_abs)
  rw [ExtendedContinuous.zero_apply]
  exact le_antisymm (le_sup_left.trans_eq (hax.symm.trans hzero_abs))
    (EReal.neg_le_neg_iff.mp (by simpa only [neg_zero] using hnx))

/-- Membership characterization for `condExpDomain`. -/
@[simp]
theorem mem_condExpDomain {y : UniversalCompletion E} :
    y ∈ condExpDomain e F ↔ |y| ∈ condExpPosDomain e F := by
  unfold condExpDomain; rfl

/-- Every embedded element `universalEmbedding e x` belongs to `condExpDomain e F`. -/
theorem universalEmbedding_mem_condExpDomain (hF : IsConditionalExpectation e F) (x : E) :
    universalEmbedding e x ∈ condExpDomain e F := by
  rw [mem_condExpDomain, ← universalEmbedding_abs e x]
  exact condExpPosDomain_universalEmbedding hF (abs_nonneg x)

/-- The unit `1` belongs to `condExpDomain e F`. -/
theorem one_mem_condExpDomain (hF : IsConditionalExpectation e F) :
    (1 : UniversalCompletion E) ∈ condExpDomain e F := by
  simpa [universalEmbedding_unit e] using universalEmbedding_mem_condExpDomain hF e

/-- `condExpDomain e F` is order-dense in `UniversalCompletion E`. -/
theorem condExpDomain_isOrderDense (hF : IsConditionalExpectation e F) :
    IsOrderDense ((condExpDomain e F : OrderIdeal (UniversalCompletion E)) :
      Set (UniversalCompletion E)) :=
  @OrderIdeal.isOrderDense_of_weakUnit_mem _ _ _ _ _
    (condExpDomain e F) (1 : UniversalCompletion E)
    isWeakUnit_one_universalCompletion (one_mem_condExpDomain hF)

/-- Definitional unfolding of `condExpExtFun`. -/
theorem condExpExtFun_def (y : UniversalCompletion E) :
    condExpExtFun e F y = condExpPosExtFun e F y⁺ - condExpPosExtFun e F y⁻ := by
  unfold condExpExtFun; rfl

/-- On nonnegative elements, `condExpExtFun` agrees with `condExpPosExtFun`. -/
theorem condExpExtFun_of_nonneg (hF : IsConditionalExpectation e F)
    {y : UniversalCompletion E} (hy : 0 ≤ y) :
    condExpExtFun e F y = condExpPosExtFun e F y := by
  rw [condExpExtFun_def, posPart_eq_self.mpr hy, negPart_eq_zero.mpr hy,
    condExpPosExtFun_zero hF, sub_zero]

/-- `condExpExtFun e F 0 = 0`. -/
@[simp]
theorem condExpExtFun_zero (hF : IsConditionalExpectation e F) :
    condExpExtFun e F 0 = 0 := by
  rw [condExpExtFun_of_nonneg hF le_rfl, condExpPosExtFun_zero hF]

/-- `condExpExtFun e F (-y) = -condExpExtFun e F y`. -/
@[simp]
theorem condExpExtFun_neg (y : UniversalCompletion E) :
    condExpExtFun e F (-y) = -condExpExtFun e F y := by
  rw [condExpExtFun_def, condExpExtFun_def, posPart_neg, negPart_neg, neg_sub]

private lemma posPart_mem_posDomain
    {y : UniversalCompletion E} (hy : y ∈ condExpDomain e F) :
    y⁺ ∈ condExpPosDomain e F :=
  condExpPosDomain_of_nonneg_le (posPart_nonneg y)
    (sup_le (le_abs_self y) (abs_nonneg y)) (mem_condExpDomain.mp hy)

private lemma negPart_mem_posDomain
    {y : UniversalCompletion E} (hy : y ∈ condExpDomain e F) :
    y⁻ ∈ condExpPosDomain e F :=
  condExpPosDomain_of_nonneg_le (negPart_nonneg y)
    (sup_le (neg_le_abs y) (abs_nonneg y)) (mem_condExpDomain.mp hy)

private lemma sub_add_add_cancel_aux {G : Type*} [AddCommGroup G]
    (a b c d e : G) : (a - b + (c - d) + e) + (b + d) = e + (a + c) := by abel

private lemma add_sub_eq_of_cross_eq {G : Type*} [AddCommGroup G]
    {p1 n1 p2 n2 p12 n12 : G} (h : p12 + (n1 + n2) = n12 + (p1 + p2)) :
    p12 - n12 = p1 - n1 + (p2 - n2) := by
  rw [sub_eq_iff_eq_add]
  calc p12 = p12 + (n1 + n2) - (n1 + n2) := (add_sub_cancel_right _ _).symm
    _ = n12 + (p1 + p2) - (n1 + n2) := by rw [h]
    _ = p1 - n1 + (p2 - n2) + n12 := by abel

/-- Additivity of `condExpExtFun` on `condExpDomain e F`. -/
theorem condExpExtFun_add
    {y z : UniversalCompletion E} (hy : y ∈ condExpDomain e F)
    (hz : z ∈ condExpDomain e F) :
    condExpExtFun e F (y + z) = condExpExtFun e F y + condExpExtFun e F z := by
  have hyz := (condExpDomain e F).add_mem hy hz
  have h1 : (y + z)⁺ + (y⁻ + z⁻) = (y + z)⁻ + (y⁺ + z⁺) := by
    have hsplit : (y + z)⁺ - (y + z)⁻ = (y⁺ - y⁻) + (z⁺ - z⁻) := by
      rw [posPart_sub_negPart, posPart_sub_negPart, posPart_sub_negPart]
    have hs : (y + z)⁺ = y⁺ - y⁻ + (z⁺ - z⁻) + (y + z)⁻ := sub_eq_iff_eq_add.mp hsplit
    rw [hs]
    exact sub_add_add_cancel_aux (y⁺) (y⁻) (z⁺) (z⁻) (y + z)⁻
  set p1 := condExpPosExtFun e F y⁺
  set n1 := condExpPosExtFun e F y⁻
  set p2 := condExpPosExtFun e F z⁺
  set n2 := condExpPosExtFun e F z⁻
  set p12 := condExpPosExtFun e F (y + z)⁺
  set n12 := condExpPosExtFun e F (y + z)⁻
  have hL1 : condExpPosExtFun e F (y⁻ + z⁻) = n1 + n2 :=
    condExpPosExtFun_add (negPart_mem_posDomain hy) (negPart_mem_posDomain hz)
  have hL2 : condExpPosExtFun e F ((y + z)⁺ + (y⁻ + z⁻)) = p12 + (n1 + n2) := by
    rw [condExpPosExtFun_add (posPart_mem_posDomain hyz)
      (condExpPosDomain_add (negPart_mem_posDomain hy) (negPart_mem_posDomain hz)), hL1]
  have hR1 : condExpPosExtFun e F (y⁺ + z⁺) = p1 + p2 :=
    condExpPosExtFun_add (posPart_mem_posDomain hy) (posPart_mem_posDomain hz)
  have hR2 : condExpPosExtFun e F ((y + z)⁻ + (y⁺ + z⁺)) = n12 + (p1 + p2) := by
    rw [condExpPosExtFun_add (negPart_mem_posDomain hyz)
      (condExpPosDomain_add (posPart_mem_posDomain hy) (posPart_mem_posDomain hz)), hR1]
  have hF_eq : p12 + (n1 + n2) = n12 + (p1 + p2) := by
    rw [← hL2, h1, hR2]
  rw [condExpExtFun_def, condExpExtFun_def, condExpExtFun_def]
  exact add_sub_eq_of_cross_eq hF_eq

/-- Scalar homogeneity of `condExpExtFun` on `condExpDomain e F`. -/
theorem condExpExtFun_smul (hF : IsConditionalExpectation e F) (c : ℝ)
    {y : UniversalCompletion E} (hy : y ∈ condExpDomain e F) :
    condExpExtFun e F (c • y) = c • condExpExtFun e F y := by
  have hpos_smul : ∀ {r : ℝ}, 0 ≤ r → ∀ {z : UniversalCompletion E}, z ∈ condExpDomain e F →
      condExpExtFun e F (r • z) = r • condExpExtFun e F z := by
    intro r hr z hz
    have hP : (r • z)⁺ = r • z⁺ := posPart_smul_of_nonneg hr z
    have hN : (r • z)⁻ = r • z⁻ := by
      rw [← posPart_neg, ← smul_neg, posPart_smul_of_nonneg hr (-z), posPart_neg]
    rw [condExpExtFun_def, hP, hN,
      condExpPosExtFun_smul hF hr (posPart_mem_posDomain hz),
      condExpPosExtFun_smul hF hr (negPart_mem_posDomain hz),
      ← smul_sub, condExpExtFun_def]
  rcases le_total 0 c with hc | hc
  · exact hpos_smul hc hy
  · simpa [neg_smul, smul_neg, condExpExtFun_neg] using
      hpos_smul (neg_nonneg.mpr hc) ((condExpDomain e F).neg_mem hy)

/-- Nonnegativity of `condExpExtFun` on nonnegative elements of `condExpDomain e F`. -/
theorem condExpExtFun_nonneg (hF : IsConditionalExpectation e F)
    {y : UniversalCompletion E} (hy : y ∈ condExpDomain e F) (hy0 : 0 ≤ y) :
    0 ≤ condExpExtFun e F y := by
  rw [condExpExtFun_of_nonneg hF hy0]
  exact condExpPosExtFun_nonneg ((abs_of_nonneg hy0) ▸ mem_condExpDomain.mp hy)

/-- Monotonicity of `condExpExtFun` on `condExpDomain e F`. -/
theorem condExpExtFun_mono (hF : IsConditionalExpectation e F)
    {y z : UniversalCompletion E} (hy : y ∈ condExpDomain e F)
    (hz : z ∈ condExpDomain e F) (hyz : y ≤ z) :
    condExpExtFun e F y ≤ condExpExtFun e F z := by
  have hdiff := condExpExtFun_nonneg hF ((condExpDomain e F).sub_mem hz hy) (sub_nonneg.mpr hyz)
  rw [sub_eq_add_neg, condExpExtFun_add hz ((condExpDomain e F).neg_mem hy),
    condExpExtFun_neg, ← sub_eq_add_neg, sub_nonneg] at hdiff
  exact hdiff

/-- Strict positivity of `condExpExtFun` on `condExpDomain e F`. -/
theorem condExpExtFun_eq_zero_of_nonneg (hF : IsConditionalExpectation e F)
    {y : UniversalCompletion E} (hy : y ∈ condExpDomain e F) (hy0 : 0 ≤ y)
    (hFy0 : condExpExtFun e F y = 0) : y = 0 := by
  rw [condExpExtFun_of_nonneg hF hy0] at hFy0
  exact condExpPosExtFun_eq_zero_of_eq_zero hF
    ((abs_of_nonneg hy0) ▸ mem_condExpDomain.mp hy) hFy0

/-- Normalization `condExpExtFun e F 1 = 1`. -/
theorem condExpExtFun_unit (hF : IsConditionalExpectation e F) :
    condExpExtFun e F 1 = 1 := by
  rw [condExpExtFun_of_nonneg hF zero_le_one, condExpPosExtFun_unit hF]

/-- Compatibility `condExpExtFun e F (universalEmbedding e x) = universalEmbedding e (F x)`. -/
theorem condExpExtFun_apply (hF : IsConditionalExpectation e F) (x : E) :
    condExpExtFun e F (universalEmbedding e x) = universalEmbedding e (F x) := by
  conv_lhs => rw [← posPart_sub_negPart x, map_sub]
  rw [sub_eq_add_neg, condExpExtFun_add (universalEmbedding_mem_condExpDomain hF x⁺)
      ((condExpDomain e F).neg_mem (universalEmbedding_mem_condExpDomain hF x⁻)),
    condExpExtFun_neg, ← sub_eq_add_neg,
    condExpExtFun_of_nonneg hF ((map_zero (universalEmbedding e)) ▸
      (universalEmbedding_le_iff e).mpr (posPart_nonneg x)),
    condExpExtFun_of_nonneg hF ((map_zero (universalEmbedding e)) ▸
      (universalEmbedding_le_iff e).mpr (negPart_nonneg x)),
    condExpPosExtFun_universalEmbedding hF (posPart_nonneg x),
    condExpPosExtFun_universalEmbedding hF (negPart_nonneg x),
    ← map_sub, ← F.map_sub, posPart_sub_negPart]

/-- Modulus bound `|condExpExtFun e F y| ≤ condExpExtFun e F |y|` for `y ∈ condExpDomain`. -/
theorem condExpExtFun_abs_le (hF : IsConditionalExpectation e F)
    {y : UniversalCompletion E} (hy : y ∈ condExpDomain e F) :
    |condExpExtFun e F y| ≤ condExpExtFun e F |y| := by
  have hyabs := (condExpDomain e F).abs_mem hy
  change condExpExtFun e F y ⊔ (-condExpExtFun e F y) ≤ condExpExtFun e F |y|
  refine sup_le (condExpExtFun_mono hF hy hyabs (le_abs_self y)) ?_
  rw [← condExpExtFun_neg]
  exact condExpExtFun_mono hF ((condExpDomain e F).neg_mem hy) hyabs (neg_le_abs y)

/-- Closure of `condExpDomain e F` under `condExpExtFun e F`. -/
theorem condExpExtFun_mem_condExpDomain (hF : IsConditionalExpectation e F)
    {y : UniversalCompletion E} (hy : y ∈ condExpDomain e F) :
    condExpExtFun e F y ∈ condExpDomain e F := by
  rw [condExpExtFun_def]
  have hP : condExpPosExtFun e F y⁺ ∈ condExpDomain e F := by
    rw [mem_condExpDomain, abs_of_nonneg (condExpPosExtFun_nonneg (posPart_mem_posDomain hy))]
    exact condExpPosExtFun_mem_posDomain hF (posPart_mem_posDomain hy)
  have hN : condExpPosExtFun e F y⁻ ∈ condExpDomain e F := by
    rw [mem_condExpDomain, abs_of_nonneg (condExpPosExtFun_nonneg (negPart_mem_posDomain hy))]
    exact condExpPosExtFun_mem_posDomain hF (negPart_mem_posDomain hy)
  exact (condExpDomain e F).sub_mem hP hN

/-- Idempotence `condExpExtFun e F (condExpExtFun e F y) = condExpExtFun e F y` on
`condExpDomain`. -/
theorem condExpExtFun_idem (hF : IsConditionalExpectation e F)
    {y : UniversalCompletion E} (hy : y ∈ condExpDomain e F) :
    condExpExtFun e F (condExpExtFun e F y) = condExpExtFun e F y := by
  have hPD : condExpPosExtFun e F y⁺ ∈ condExpDomain e F := by
    rw [mem_condExpDomain, abs_of_nonneg (condExpPosExtFun_nonneg (posPart_mem_posDomain hy))]
    exact condExpPosExtFun_mem_posDomain hF (posPart_mem_posDomain hy)
  have hND : condExpPosExtFun e F y⁻ ∈ condExpDomain e F := by
    rw [mem_condExpDomain, abs_of_nonneg (condExpPosExtFun_nonneg (negPart_mem_posDomain hy))]
    exact condExpPosExtFun_mem_posDomain hF (negPart_mem_posDomain hy)
  have hinner : condExpExtFun e F y =
      condExpPosExtFun e F y⁺ + -condExpPosExtFun e F y⁻ := by
    rw [condExpExtFun_def, sub_eq_add_neg]
  conv_lhs => rw [hinner]
  rw [condExpExtFun_add hPD ((condExpDomain e F).neg_mem hND), condExpExtFun_neg,
    ← sub_eq_add_neg,
    condExpExtFun_of_nonneg hF (condExpPosExtFun_nonneg (posPart_mem_posDomain hy)),
    condExpExtFun_of_nonneg hF (condExpPosExtFun_nonneg (negPart_mem_posDomain hy)),
    condExpPosExtFun_idem hF (posPart_mem_posDomain hy),
    condExpPosExtFun_idem hF (negPart_mem_posDomain hy), ← condExpExtFun_def]

/-- Signed directed-supremum preservation for `condExpExtFun` on `condExpDomain`. -/
theorem condExpExtFun_isLUB_of_directedOn (hF : IsConditionalExpectation e F)
    {S : Set (UniversalCompletion E)} (hSne : S.Nonempty)
    (hSD : ∀ s ∈ S, s ∈ condExpDomain e F) (hdir : DirectedOn (· ≤ ·) S)
    {y : UniversalCompletion E} (hyD : y ∈ condExpDomain e F) (hy : IsLUB S y) :
    IsLUB (condExpExtFun e F '' S) (condExpExtFun e F y) := by
  obtain ⟨s₀, hs₀⟩ := hSne
  let T : Set (UniversalCompletion E) := {z : UniversalCompletion E | ∃ s ∈ S, s₀ ≤ s ∧ s - s₀ = z}
  have hTne : T.Nonempty := ⟨0, s₀, hs₀, le_rfl, sub_self s₀⟩
  have hTD : T ⊆ condExpPosDomain e F := by
    rintro z ⟨s, hs, hss₀, rfl⟩
    simpa [abs_of_nonneg (sub_nonneg.mpr hss₀)] using
      mem_condExpDomain.mp ((condExpDomain e F).sub_mem (hSD s hs) (hSD s₀ hs₀))
  have hTdir : DirectedOn (· ≤ ·) T := by
    rintro _ ⟨s₁, hs₁, h₁, rfl⟩ _ ⟨s₂, hs₂, _, rfl⟩
    obtain ⟨s₃, hs₃, hs₁₃, hs₂₃⟩ := hdir s₁ hs₁ s₂ hs₂
    exact ⟨s₃ - s₀, ⟨s₃, hs₃, h₁.trans hs₁₃, rfl⟩, sub_le_sub_right hs₁₃ s₀,
      sub_le_sub_right hs₂₃ s₀⟩
  have hy_sub_D : y - s₀ ∈ condExpPosDomain e F := by
    simpa [abs_of_nonneg (sub_nonneg.mpr (hy.1 hs₀))] using
      mem_condExpDomain.mp ((condExpDomain e F).sub_mem hyD (hSD s₀ hs₀))
  have hlub_T : IsLUB T (y - s₀) := by
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rintro _ ⟨s, hs, _, rfl⟩
      exact sub_le_sub_right (hy.1 hs) s₀
    · refine sub_le_iff_le_add.mpr (hy.2 fun s hs ↦ ?_)
      obtain ⟨s', hs', hss', hs₀s'⟩ := hdir s hs s₀ hs₀
      exact hss'.trans (sub_le_iff_le_add.mp (hw ⟨s', hs', hs₀s', rfl⟩))
  have hlub_FT := condExpPosExtFun_isLUB_of_directedOn hF hTne hTD hTdir hy_sub_D hlub_T
  refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact condExpExtFun_mono hF (hSD s hs) hyD (hy.1 hs),
    fun w hw ↦ ?_⟩
  have hle := hlub_FT.2 (by
    rintro _ ⟨z, ⟨s, hs, hss₀, rfl⟩, rfl⟩
    rw [← condExpExtFun_of_nonneg hF (sub_nonneg.mpr hss₀), sub_eq_add_neg,
      condExpExtFun_add (hSD s hs) ((condExpDomain e F).neg_mem (hSD s₀ hs₀)),
      condExpExtFun_neg, ← sub_eq_add_neg]
    exact sub_le_sub_right (hw ⟨s, hs, rfl⟩) _)
  rw [← condExpExtFun_of_nonneg hF (sub_nonneg.mpr (hy.1 hs₀)), sub_eq_add_neg,
    condExpExtFun_add hyD ((condExpDomain e F).neg_mem (hSD s₀ hs₀)),
    condExpExtFun_neg, ← sub_eq_add_neg] at hle
  exact (sub_le_sub_iff_right _).mp hle

/-- Signed downward-directed infimum preservation for `condExpExtFun` on `condExpDomain`. -/
theorem condExpExtFun_isGLB_of_directedOn (hF : IsConditionalExpectation e F)
    {S : Set (UniversalCompletion E)} (hSne : S.Nonempty)
    (hSD : ∀ s ∈ S, s ∈ condExpDomain e F) (hdir : DirectedOn (· ≥ ·) S)
    {y : UniversalCompletion E} (hyD : y ∈ condExpDomain e F) (hy : IsGLB S y) :
    IsGLB (condExpExtFun e F '' S) (condExpExtFun e F y) := by
  have hlub := condExpExtFun_isLUB_of_directedOn hF (hSne.image Neg.neg)
    (by rintro _ ⟨s, hs, rfl⟩; exact (condExpDomain e F).neg_mem (hSD s hs))
    (by rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
        obtain ⟨s₃, hs₃, hs₃₁, hs₃₂⟩ := hdir s₁ hs₁ s₂ hs₂
        exact ⟨-s₃, ⟨s₃, hs₃, rfl⟩, neg_le_neg hs₃₁, neg_le_neg hs₃₂⟩)
    ((condExpDomain e F).neg_mem hyD)
    ⟨by rintro _ ⟨s, hs, rfl⟩; exact neg_le_neg (hy.1 hs),
      fun _ hw ↦ neg_le.mp (hy.2 fun s hs ↦ neg_le.mp (hw ⟨s, hs, rfl⟩))⟩
  refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact condExpExtFun_mono hF hyD (hSD s hs) (hy.1 hs),
    fun w hw ↦ ?_⟩
  have hnw : condExpExtFun e F (-y) ≤ -w := hlub.2 (by
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩; rw [condExpExtFun_neg]; exact neg_le_neg (hw ⟨s, hs, rfl⟩))
  rwa [condExpExtFun_neg, neg_le_neg_iff] at hnw

end SignedDomainAPI

/-- The unique extension of `F` to a linear endomorphism `condExpExt` of `condExpDomain`. -/
noncomputable def condExpExt (e : E) [IsWeakUnit e] (F : E →ₗ[ℝ] E)
    (hF : IsConditionalExpectation e F) :
    ↥(condExpDomain e F) →ₗ[ℝ] ↥(condExpDomain e F) where
  toFun y := ⟨condExpExtFun e F y.1, condExpExtFun_mem_condExpDomain hF y.2⟩
  map_add' y z := Subtype.ext (condExpExtFun_add y.2 z.2)
  map_smul' c y := Subtype.ext (condExpExtFun_smul hF c y.2)

/-- Coercion of `condExpExt` to `UniversalCompletion E`. -/
@[simp]
theorem coe_condExpExt {e : E} [IsWeakUnit e] {F : E →ₗ[ℝ] E}
    (hF : IsConditionalExpectation e F) (y : ↥(condExpDomain e F)) :
    (condExpExt e F hF y : UniversalCompletion E) =
      condExpExtFun e F (y : UniversalCompletion E) := by
  unfold condExpExt; rfl

/-- The constant function `1` in `condExpDomain e F` is a weak order unit. -/
theorem isWeakUnit_condExpDomain {e : E} [IsWeakUnit e] {F : E →ₗ[ℝ] E}
    (hF : IsConditionalExpectation e F) :
    IsWeakUnit (⟨1, one_mem_condExpDomain hF⟩ : ↥(condExpDomain e F)) := by
  refine (isWeakUnit_iff _).mpr ⟨Subtype.mk_le_mk.mpr zero_le_one, fun x hx ↦ Subtype.ext ?_⟩
  exact isWeakUnit_one_universalCompletion.eq_zero_of_abs_inf_eq_zero x.1
    (congrArg Subtype.val hx)

/-- The extension `condExpExt e F hF` is a conditional expectation operator on `condExpDomain`. -/
theorem isConditionalExpectation_condExpExt {e : E} [IsWeakUnit e] {F : E →ₗ[ℝ] E}
    (hF : IsConditionalExpectation e F) :
    IsConditionalExpectation (⟨1, one_mem_condExpDomain hF⟩ : ↥(condExpDomain e F))
      (condExpExt e F hF) where
  map_nonneg y hy := condExpExtFun_nonneg hF y.2 hy
  eq_zero_of_nonneg_map_eq_zero y hy hy0 :=
    Subtype.ext (condExpExtFun_eq_zero_of_nonneg hF y.2 hy (congrArg Subtype.val hy0))
  orderContinuous := by
    intro Γ _ _ _ x a ⟨S, ⟨s₀, hs₀⟩, hdir, hglb, hbound⟩
    have hS0 : ∀ s ∈ S, (0 : ↥(condExpDomain e F)) ≤ s := fun s hs ↦ hglb.1 hs
    have hglb_U : IsGLB (Subtype.val '' S) (0 : UniversalCompletion E) := by
      refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact hS0 s hs, fun b hb ↦ ?_⟩
      have hbD : b ⊔ 0 ∈ condExpDomain e F :=
        (condExpDomain e F).mem_of_le_of_le le_sup_right
          (sup_le (hb ⟨s₀, hs₀, rfl⟩) (hS0 s₀ hs₀)) (condExpDomain e F).zero_mem s₀.2
      have hle0 : (⟨b ⊔ 0, hbD⟩ : ↥(condExpDomain e F)) ≤ 0 :=
        hglb.2 fun s hs ↦ Subtype.mk_le_mk.mpr (sup_le (hb ⟨s, hs, rfl⟩) (hS0 s hs))
      exact le_sup_left.trans (Subtype.mk_le_mk.mp hle0)
    have hF_glb_U := condExpExtFun_isGLB_of_directedOn hF (S := Subtype.val '' S)
      ⟨s₀.1, s₀, hs₀, rfl⟩
      (by rintro _ ⟨s, _, rfl⟩; exact s.2)
      (by rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
          obtain ⟨s₃, hs₃, h₃₁, h₃₂⟩ := hdir s₁ hs₁ s₂ hs₂
          exact ⟨s₃.1, ⟨s₃, hs₃, rfl⟩, h₃₁, h₃₂⟩)
      (condExpDomain e F).zero_mem hglb_U
    rw [condExpExtFun_zero hF] at hF_glb_U
    refine ⟨condExpExt e F hF '' S, ⟨condExpExt e F hF s₀, s₀, hs₀, rfl⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      obtain ⟨w, hw, hwu, hwv⟩ := hdir u hu v hv
      exact ⟨condExpExt e F hF w, ⟨w, hw, rfl⟩,
        condExpExtFun_mono hF w.2 u.2 hwu, condExpExtFun_mono hF w.2 v.2 hwv⟩
    · refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact condExpExtFun_nonneg hF s.2 (hS0 s hs),
        fun w hw ↦ hF_glb_U.2 (by rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact hw ⟨s, hs, rfl⟩)⟩
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨γ₀, hγ₀⟩ := hbound s hs
      refine ⟨γ₀, fun γ hγ ↦ ?_⟩
      have habs : |condExpExt e F hF (x γ) - condExpExt e F hF a| ≤
          condExpExt e F hF |x γ - a| := by
        rw [← (condExpExt e F hF).map_sub (x γ) a]
        exact condExpExtFun_abs_le hF ((x γ - a).2)
      exact habs.trans (condExpExtFun_mono hF (|x γ - a|).2 s.2 (hγ₀ γ hγ))
  idem y := Subtype.ext (condExpExtFun_idem hF y.2)
  map_unit := Subtype.ext (condExpExtFun_unit hF)

/-- Bundled conditional Riesz triple on `(condExpDomain e F, 1, condExpExt)`. -/
noncomputable def condExpExtTriple (e : E) [IsWeakUnit e] (F : E →ₗ[ℝ] E)
    (hF : IsConditionalExpectation e F) :
    ConditionalRieszTriple ↥(condExpDomain e F) where
  unit := ⟨1, one_mem_condExpDomain hF⟩
  condExp := condExpExt e F hF
  isWeakUnit := isWeakUnit_condExpDomain hF
  isCondExp := isConditionalExpectation_condExpExt hF

/-- `F`-universal completeness of the positive natural domain: if `S ⊆ condExpPosDomain e F`
is nonempty, pairwise disjoint, and the finite partial sums of `{condExpExtFun e F s | s ∈ S}` are
bounded above in `UniversalCompletion E`, then `sSup S ∈ condExpPosDomain e F` and
`condExpExtFun e F (sSup S) ≤ b`. -/
theorem condExpPosDomain_sSup_of_disjoint_bdd {e : E} [IsWeakUnit e] {F : E →ₗ[ℝ] E}
    (hF : IsConditionalExpectation e F)
    {S : Set (UniversalCompletion E)} (hSne : S.Nonempty) (hSD : S ⊆ condExpPosDomain e F)
    (hdisj : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → s ⊓ t = 0) {b : UniversalCompletion E}
    (hb : ∀ A : Finset S, ∑ a ∈ A, condExpExtFun e F a.1 ≤ b) :
    sSup S ∈ condExpPosDomain e F ∧ condExpExtFun e F (sSup S) ≤ b := by
  have hSpos : ∀ s ∈ S, 0 ≤ s := fun s hs ↦ (mem_condExpPosDomain.mp (hSD hs)).1
  have hSdisj : S.Pairwise (VectorLattice.Disjoint (E := UniversalCompletion E)) := by
    intro s hs t ht hst
    rw [VectorLattice.disjoint_iff, abs_of_nonneg (hSpos s hs), abs_of_nonneg (hSpos t ht)]
    exact hdisj s hs t ht hst
  obtain ⟨s₀, hs₀_lub⟩ := extendedContinuous_isLaterallyComplete S hSne hSpos hSdisj
  rw [hs₀_lub.csSup_eq hSne]
  have hs₀_nonneg : 0 ≤ s₀ :=
    (hSpos hSne.some hSne.some_mem).trans (hs₀_lub.1 hSne.some_mem)
  have h_all_u : ∀ u : E, 0 ≤ u → universalEmbedding e u ≤ s₀ →
      universalEmbedding e (F u) ≤ b := by
    intro u hu0 hus₀
    choose v hv0 hvu hv_eq using fun s : S ↦ exists_embed_inf_le (e := e) hu0 (hSpos s.1 s.2)
    have hv_disj : ∀ s t : S, s ≠ t → v s ⊓ v t = 0 := fun s t hst ↦ by
      rw [← (universalEmbedding_injective e).eq_iff, universalEmbedding_inf, map_zero,
        hv_eq s, hv_eq t]
      refine le_antisymm ((inf_le_inf inf_le_right inf_le_right).trans_eq
        (hdisj s.1 s.2 t.1 t.2 (fun heq ↦ hst (Subtype.ext heq)))) ?_
      exact le_inf (le_inf ((map_zero (universalEmbedding e)) ▸
          (universalEmbedding_le_iff e).mpr hu0) (hSpos s.1 s.2))
        (le_inf ((map_zero (universalEmbedding e)) ▸
          (universalEmbedding_le_iff e).mpr hu0) (hSpos t.1 t.2))
    let w : Finset S → E := fun A ↦ ∑ a ∈ A, v a
    have hw_le : ∀ A : Finset S, w A ≤ u := fun A ↦ by
      rcases A.eq_empty_or_nonempty with rfl | hAne
      · simp [w, hu0]
      · rw [show w A = A.sup' hAne v from sum_finset_eq_sup'_of_disjoint A hAne v
          (fun a _ ↦ hv0 a) (fun a _ a' _ haa' ↦ hv_disj a a' haa')]
        exact Finset.sup'_le hAne v (fun a _ ↦ hvu a)
    have hW_dir : DirectedOn (· ≤ ·) (Set.range w) := by
      rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
      classical
      exact ⟨w (A ∪ B), ⟨A ∪ B, rfl⟩,
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun a _ _ ↦ hv0 a),
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun a _ _ ↦ hv0 a)⟩
    have hlub_inf := isLUB_image_inf_left hs₀_lub (universalEmbedding e u)
    rw [inf_eq_left.mpr hus₀] at hlub_inf
    have hlub_w_emb := universalEmbedding_isLUB e
      (isLUB_csSup (Set.range_nonempty w) ⟨u, by rintro _ ⟨A, rfl⟩; exact hw_le A⟩)
    have h_lub_range : IsLUB (universalEmbedding e '' Set.range w) (universalEmbedding e u) := by
      refine ⟨by rintro _ ⟨_, ⟨A, rfl⟩, rfl⟩; exact (universalEmbedding_le_iff e).mpr (hw_le A),
        fun z hz ↦ hlub_inf.2 ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      dsimp only
      rw [← hv_eq ⟨s, hs⟩, show v ⟨s, hs⟩ = w {⟨s, hs⟩} by simp [w]]
      exact hz ⟨w {⟨s, hs⟩}, ⟨{⟨s, hs⟩}, rfl⟩, rfl⟩
    have h_sup_eq : sSup (Set.range w) = u :=
      universalEmbedding_injective e (hlub_w_emb.unique h_lub_range)
    have h_sup_w : IsLUB (universalEmbedding e '' Set.range w) (universalEmbedding e u) :=
      h_sup_eq ▸ hlub_w_emb
    refine (embed_isLUB_of_directedOn hF (Set.range_nonempty w) hW_dir
      ⟨u, by rintro _ ⟨A, rfl⟩; exact hw_le A⟩ h_sup_w).2 ?_
    rintro _ ⟨_, ⟨A, rfl⟩, rfl⟩
    dsimp only
    rw [show universalEmbedding e (F (w A)) = ∑ a ∈ A, universalEmbedding e (F (v a)) by
      simp [w, map_sum]]
    refine (Finset.sum_le_sum fun a _ ↦ ?_).trans (hb A)
    have haD := mem_condExpPosDomain.mp (hSD a.2)
    rw [condExpExtFun_of_nonneg hF haD.1, condExpPosExtFun_def]
    exact le_csSup haD.2 ⟨v a, hv0 a, (hv_eq a) ▸ inf_le_right, rfl⟩
  have hs₀_D : s₀ ∈ condExpPosDomain e F :=
    mem_condExpPosDomain.mpr ⟨hs₀_nonneg, ⟨b, by
      rintro _ ⟨u, hu0, hus₀, rfl⟩; exact h_all_u u hu0 hus₀⟩⟩
  refine ⟨hs₀_D, ?_⟩
  rw [condExpExtFun_of_nonneg hF hs₀_nonneg, condExpPosExtFun_def]
  exact csSup_le ⟨0, zero_mem_posApprox hs₀_nonneg⟩ (by
    rintro _ ⟨u, hu0, hus₀, rfl⟩; exact h_all_u u hu0 hus₀)

end SignedDomainAndExtension

section RangeAndUniversalCompleteness

variable {E : Type u} [AddCommGroup E] [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]

/-- The range `R(F̂) ⊆ UniversalCompletion E` of `condExpExt`. -/
noncomputable def condExpRange (e : E) [IsWeakUnit e] (F : E →ₗ[ℝ] E)
    (hF : IsConditionalExpectation e F) : Submodule ℝ (UniversalCompletion E) where
  carrier := {y : UniversalCompletion E | y ∈ condExpDomain e F ∧ condExpExtFun e F y = y}
  zero_mem' := ⟨(condExpDomain e F).zero_mem, condExpExtFun_zero hF⟩
  add_mem' := by
    rintro a b ⟨haD, ha⟩ ⟨hbD, hb⟩
    exact ⟨(condExpDomain e F).add_mem haD hbD, by rw [condExpExtFun_add haD hbD, ha, hb]⟩
  smul_mem' := by
    rintro c a ⟨haD, ha⟩
    exact ⟨(condExpDomain e F).smul_mem c haD, by rw [condExpExtFun_smul hF c haD, ha]⟩

section RangeAPI

variable {e : E} [IsWeakUnit e] {F : E →ₗ[ℝ] E}

/-- Membership characterization for `condExpRange e F hF`. -/
@[simp]
theorem mem_condExpRange_iff (hF : IsConditionalExpectation e F) {y : UniversalCompletion E} :
    y ∈ condExpRange e F hF ↔ y ∈ condExpDomain e F ∧ condExpExtFun e F y = y := by
  unfold condExpRange; rfl

/-- `condExpRange e F hF` is contained in `condExpDomain e F`. -/
theorem condExpRange_subset_condExpDomain (hF : IsConditionalExpectation e F)
    {y : UniversalCompletion E} (hy : y ∈ condExpRange e F hF) :
    y ∈ condExpDomain e F :=
  ((mem_condExpRange_iff hF).mp hy).1

/-- Every element of `LinearMap.range F` embeds into `condExpRange e F hF`. -/
theorem mem_range_mem_condExpRange (hF : IsConditionalExpectation e F) {x : E}
    (hx : x ∈ LinearMap.range F) : universalEmbedding e x ∈ condExpRange e F hF := by
  refine (mem_condExpRange_iff hF).mpr ⟨universalEmbedding_mem_condExpDomain hF x, ?_⟩
  rw [condExpExtFun_apply hF, hF.mem_range_iff.mp hx]

/-- `1` belongs to `condExpRange e F hF`. -/
theorem one_mem_condExpRange (hF : IsConditionalExpectation e F) :
    (1 : UniversalCompletion E) ∈ condExpRange e F hF :=
  (mem_condExpRange_iff hF).mpr ⟨one_mem_condExpDomain hF, condExpExtFun_unit hF⟩

/-- `condExpExtFun e F y` belongs to `condExpRange e F hF` for every `y ∈ condExpDomain`. -/
theorem condExpExtFun_mem_condExpRange (hF : IsConditionalExpectation e F)
    {y : UniversalCompletion E} (hy : y ∈ condExpDomain e F) :
    condExpExtFun e F y ∈ condExpRange e F hF :=
  (mem_condExpRange_iff hF).mpr
    ⟨condExpExtFun_mem_condExpDomain hF hy, condExpExtFun_idem hF hy⟩

/-- Closure of `condExpRange` under binary `⊔`. -/
theorem condExpRange_sup_mem (hF : IsConditionalExpectation e F)
    {a b : UniversalCompletion E} (ha : a ∈ condExpRange e F hF)
    (hb : b ∈ condExpRange e F hF) : a ⊔ b ∈ condExpRange e F hF := by
  have haD := condExpRange_subset_condExpDomain hF ha
  have hbD := condExpRange_subset_condExpDomain hF hb
  have hExt : IsConditionalExpectation _ (condExpExt e F hF) :=
    isConditionalExpectation_condExpExt hF
  have ha' : (⟨a, haD⟩ : ↥(condExpDomain e F)) ∈ LinearMap.range (condExpExt e F hF) :=
    hExt.mem_range_iff.mpr (Subtype.ext ((mem_condExpRange_iff hF).mp ha).2)
  have hb' : (⟨b, hbD⟩ : ↥(condExpDomain e F)) ∈ LinearMap.range (condExpExt e F hF) :=
    hExt.mem_range_iff.mpr (Subtype.ext ((mem_condExpRange_iff hF).mp hb).2)
  have hsup := hExt.sup_mem_range ha' hb'
  exact (mem_condExpRange_iff hF).mpr
    ⟨(condExpDomain e F).sup_mem haD hbD, congrArg Subtype.val (hExt.mem_range_iff.mp hsup)⟩

/-- Closure of `condExpRange` under binary `⊓`. -/
theorem condExpRange_inf_mem (hF : IsConditionalExpectation e F)
    {a b : UniversalCompletion E} (ha : a ∈ condExpRange e F hF)
    (hb : b ∈ condExpRange e F hF) : a ⊓ b ∈ condExpRange e F hF := by
  have h := (condExpRange e F hF).neg_mem
    (condExpRange_sup_mem hF ((condExpRange e F hF).neg_mem ha) ((condExpRange e F hF).neg_mem hb))
  rwa [← neg_inf, neg_neg] at h

/-- Closure of `condExpRange` under `|·|`. -/
theorem condExpRange_abs_mem (hF : IsConditionalExpectation e F)
    {a : UniversalCompletion E} (ha : a ∈ condExpRange e F hF) :
    |a| ∈ condExpRange e F hF :=
  condExpRange_sup_mem hF ha ((condExpRange e F hF).neg_mem ha)

/-- Closure of `condExpRange` under positive parts. -/
theorem condExpRange_posPart_mem (hF : IsConditionalExpectation e F)
    {a : UniversalCompletion E} (ha : a ∈ condExpRange e F hF) :
    a⁺ ∈ condExpRange e F hF :=
  condExpRange_sup_mem hF ha (condExpRange e F hF).zero_mem

/-- Closure of `condExpRange` under negative parts. -/
theorem condExpRange_negPart_mem (hF : IsConditionalExpectation e F)
    {a : UniversalCompletion E} (ha : a ∈ condExpRange e F hF) :
    a⁻ ∈ condExpRange e F hF :=
  condExpRange_sup_mem hF ((condExpRange e F hF).neg_mem ha) (condExpRange e F hF).zero_mem

/-- Every nonempty bounded-above subset `S ⊆ condExpRange e F hF` has its supremum inside
`condExpRange e F hF`. -/
theorem condExpRange_sSup_mem (hF : IsConditionalExpectation e F)
    {S : Set (UniversalCompletion E)} (hSne : S.Nonempty) (hbdd : BddAbove S)
    (hSR : ∀ s ∈ S, s ∈ condExpRange e F hF) :
    sSup S ∈ condExpRange e F hF := by
  obtain ⟨s₀, hs₀⟩ := hSne
  let T : Set (UniversalCompletion E) :=
    {t : UniversalCompletion E | 0 ≤ t ∧ t ∈ condExpRange e F hF ∧ t ≤ sSup S - s₀}
  have h0T : (0 : UniversalCompletion E) ∈ T :=
    ⟨le_rfl, (condExpRange e F hF).zero_mem, sub_nonneg.mpr (le_csSup hbdd hs₀)⟩
  have hTdir : DirectedOn (· ≤ ·) T := fun t₁ ⟨ht₁0, ht₁R, ht₁⟩ t₂ ⟨_, ht₂R, ht₂⟩ ↦
    ⟨t₁ ⊔ t₂, ⟨le_sup_of_le_left ht₁0, condExpRange_sup_mem hF ht₁R ht₂R, sup_le ht₁ ht₂⟩,
      le_sup_left, le_sup_right⟩
  have hT_lub : IsLUB T (sSup S - s₀) := by
    have hlub := isLUB_csSup ⟨s₀, hs₀⟩ hbdd
    refine ⟨fun _ ⟨_, _, ht⟩ ↦ ht, fun w hw ↦ sub_le_iff_le_add.mpr (hlub.2 fun a ha ↦ ?_)⟩
    have haR : (a ⊔ s₀) - s₀ ∈ T :=
      ⟨sub_nonneg.mpr le_sup_right, (condExpRange e F hF).sub_mem
          (condExpRange_sup_mem hF (hSR a ha) (hSR s₀ hs₀)) (hSR s₀ hs₀),
        sub_le_sub_right (sup_le (hlub.1 ha) (hlub.1 hs₀)) s₀⟩
    exact le_trans le_sup_left (sub_le_iff_le_add.mp (hw haR))
  have h_pos_sub : ∀ x : E, 0 ≤ x → universalEmbedding e x ≤ sSup S - s₀ →
      universalEmbedding e (F x) ≤ sSup S - s₀ := by
    intro x hx0 hxs
    let U : Set E :=
      {u : E | 0 ≤ u ∧ ∃ t ∈ T, universalEmbedding e u = universalEmbedding e x ⊓ t}
    have hx_emb0 : (0 : UniversalCompletion E) ≤ universalEmbedding e x :=
      (map_zero (universalEmbedding e)) ▸ (universalEmbedding_le_iff e).mpr hx0
    have hUne : U.Nonempty := ⟨0, le_rfl, 0, h0T, by simp [inf_of_le_right hx_emb0]⟩
    have hUdir : DirectedOn (· ≤ ·) U := fun u₁ ⟨_, t₁, ht₁, hu₁⟩ u₂ ⟨_, t₂, ht₂, hu₂⟩ ↦ by
      obtain ⟨t₃, ht₃, ht₁₃, ht₂₃⟩ := hTdir t₁ ht₁ t₂ ht₂
      obtain ⟨u₃, hu₃0, _, hu₃⟩ := exists_embed_inf_le (e := e) hx0 ht₃.1
      refine ⟨u₃, ⟨hu₃0, t₃, ht₃, hu₃⟩, ?_, ?_⟩
      · dsimp only; rw [← universalEmbedding_le_iff e, hu₁, hu₃]; exact inf_le_inf_left _ ht₁₃
      · dsimp only; rw [← universalEmbedding_le_iff e, hu₂, hu₃]; exact inf_le_inf_left _ ht₂₃
    have himg_U : universalEmbedding e '' U = (universalEmbedding e x ⊓ ·) '' T := by
      ext v
      constructor
      · rintro ⟨u, ⟨_, t, ht, hu⟩, rfl⟩; exact ⟨t, ht, hu.symm⟩
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨u, hu0, _, hu⟩ := exists_embed_inf_le (e := e) hx0 ht.1
        exact ⟨u, ⟨hu0, t, ht, hu⟩, hu⟩
    have hlub_inf := isLUB_image_inf_left hT_lub (universalEmbedding e x)
    rw [inf_eq_left.mpr hxs, ← himg_U] at hlub_inf
    refine (embed_isLUB_of_directedOn hF hUne hUdir
      ⟨x, fun u ⟨_, _, _, hu⟩ ↦ by rw [← universalEmbedding_le_iff e, hu]; exact inf_le_left⟩
      hlub_inf).2 ?_
    rintro _ ⟨u, ⟨_, t, ht, hu⟩, rfl⟩
    dsimp only
    rw [← condExpExtFun_apply hF u]
    calc condExpExtFun e F (universalEmbedding e u)
        ≤ condExpExtFun e F t := condExpExtFun_mono hF (universalEmbedding_mem_condExpDomain hF u)
          (condExpRange_subset_condExpDomain hF ht.2.1) (hu ▸ inf_le_right)
      _ = t := ((mem_condExpRange_iff hF).mp ht.2.1).2
      _ ≤ sSup S - s₀ := ht.2.2
  have hsub_posD : sSup S - s₀ ∈ condExpPosDomain e F :=
    mem_condExpPosDomain.mpr ⟨sub_nonneg.mpr (le_csSup hbdd hs₀),
      ⟨sSup S - s₀, by rintro _ ⟨x, hx0, hxs, rfl⟩; exact h_pos_sub x hx0 hxs⟩⟩
  have hsub_D : sSup S - s₀ ∈ condExpDomain e F := by
    rwa [mem_condExpDomain, abs_of_nonneg (sub_nonneg.mpr (le_csSup hbdd hs₀))]
  have hsSup_D : sSup S ∈ condExpDomain e F := by
    have h := (condExpDomain e F).add_mem hsub_D
      (condExpRange_subset_condExpDomain hF (hSR s₀ hs₀))
    simpa [sub_add_cancel] using h
  refine (mem_condExpRange_iff hF).mpr ⟨hsSup_D, le_antisymm ?_ ?_⟩
  · have hsub_ext_le : condExpExtFun e F (sSup S - s₀) ≤ sSup S - s₀ := by
      rw [condExpExtFun_of_nonneg hF (sub_nonneg.mpr (le_csSup hbdd hs₀)), condExpPosExtFun_def]
      exact csSup_le ⟨0, zero_mem_posApprox (sub_nonneg.mpr (le_csSup hbdd hs₀))⟩
        (by rintro _ ⟨x, hx0, hxs, rfl⟩; exact h_pos_sub x hx0 hxs)
    have hs₀_eq : condExpExtFun e F s₀ = s₀ := ((mem_condExpRange_iff hF).mp (hSR s₀ hs₀)).2
    have hadd := add_le_add hsub_ext_le hs₀_eq.le
    rw [← condExpExtFun_add hsub_D (condExpRange_subset_condExpDomain hF (hSR s₀ hs₀)),
      sub_add_cancel] at hadd
    exact hadd
  · refine csSup_le ⟨s₀, hs₀⟩ fun s hs ↦ ?_
    calc s = condExpExtFun e F s := ((mem_condExpRange_iff hF).mp (hSR s hs)).2.symm
      _ ≤ condExpExtFun e F (sSup S) := condExpExtFun_mono hF
          (condExpRange_subset_condExpDomain hF (hSR s hs)) hsSup_D (le_csSup hbdd hs)

/-- Every nonempty bounded-below subset `S ⊆ condExpRange e F hF` has its infimum inside
`condExpRange e F hF`. -/
theorem condExpRange_sInf_mem (hF : IsConditionalExpectation e F)
    {S : Set (UniversalCompletion E)} (hSne : S.Nonempty) (hbdd : BddBelow S)
    (hSR : ∀ s ∈ S, s ∈ condExpRange e F hF) :
    sInf S ∈ condExpRange e F hF := by
  obtain ⟨b, hb⟩ := hbdd
  have hneg_mem : sSup (Neg.neg '' S) ∈ condExpRange e F hF :=
    condExpRange_sSup_mem hF (hSne.image Neg.neg)
      ⟨-b, by rintro _ ⟨s, hs, rfl⟩; exact neg_le_neg (hb hs)⟩
      (by rintro _ ⟨s, hs, rfl⟩; exact (condExpRange e F hF).neg_mem (hSR s hs))
  have hneg_eq : sInf S = -sSup (Neg.neg '' S) := by
    have hLUB := isLUB_csSup (hSne.image Neg.neg)
      ⟨-b, by rintro _ ⟨s, hs, rfl⟩; exact neg_le_neg (hb hs)⟩
    have hGLB : IsGLB S (-sSup (Neg.neg '' S)) :=
      ⟨fun s hs ↦ neg_le.mp (hLUB.1 ⟨s, hs, rfl⟩),
        fun w hw ↦ le_neg.mp (hLUB.2 (by rintro _ ⟨s, hs, rfl⟩; exact neg_le_neg (hw hs)))⟩
    exact hGLB.csInf_eq hSne
  rw [hneg_eq]
  exact (condExpRange e F hF).neg_mem hneg_mem

/-- Lateral completeness of `condExpRange e F hF`: every nonempty pairwise disjoint subset of
nonnegative elements of `condExpRange e F hF` has its supremum inside `condExpRange e F hF`. -/
theorem condExpRange_sSup_mem_of_disjoint (hF : IsConditionalExpectation e F)
    {S : Set (UniversalCompletion E)} (hSne : S.Nonempty)
    (hSR : ∀ s ∈ S, s ∈ condExpRange e F hF) (hSpos : ∀ s ∈ S, 0 ≤ s)
    (hdisj : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → s ⊓ t = 0) :
    sSup S ∈ condExpRange e F hF := by
  have hSdisj : S.Pairwise (VectorLattice.Disjoint (E := UniversalCompletion E)) := by
    intro s hs t ht hst
    rw [VectorLattice.disjoint_iff, abs_of_nonneg (hSpos s hs), abs_of_nonneg (hSpos t ht)]
    exact hdisj s hs t ht hst
  obtain ⟨s₀, hs₀_lub⟩ := extendedContinuous_isLaterallyComplete S hSne hSpos hSdisj
  have hs₀_eq : sSup S = s₀ := hs₀_lub.csSup_eq hSne
  have hSD : S ⊆ condExpPosDomain e F := fun s hs ↦ by
    have hsD := condExpRange_subset_condExpDomain hF (hSR s hs)
    simpa [abs_of_nonneg (hSpos s hs)] using mem_condExpDomain.mp hsD
  have hb : ∀ A : Finset S, ∑ a ∈ A, condExpExtFun e F a.1 ≤ s₀ := fun A ↦ by
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · simpa using (hSpos hSne.some hSne.some_mem).trans (hs₀_lub.1 hSne.some_mem)
    · have hsum : ∑ a ∈ A, condExpExtFun e F a.1 = ∑ a ∈ A, a.1 :=
        Finset.sum_congr rfl fun a _ ↦ ((mem_condExpRange_iff hF).mp (hSR a.1 a.2)).2
      rw [hsum, sum_finset_eq_sup'_of_disjoint A hAne Subtype.val
        (fun a _ ↦ hSpos a.1 a.2)
        (fun a _ a' _ haa' ↦ hdisj a.1 a.2 a'.1 a'.2 (fun heq ↦ haa' (Subtype.ext heq)))]
      exact Finset.sup'_le hAne Subtype.val (fun a _ ↦ hs₀_lub.1 a.2)
  obtain ⟨hs_posD, hExt_le⟩ := condExpPosDomain_sSup_of_disjoint_bdd hF hSne hSD hdisj hb
  have hs₀_nonneg : 0 ≤ sSup S :=
    (hSpos hSne.some hSne.some_mem).trans (hs₀_eq ▸ hs₀_lub.1 hSne.some_mem)
  have hsD : sSup S ∈ condExpDomain e F := by
    rwa [mem_condExpDomain, abs_of_nonneg hs₀_nonneg]
  have hs₀D : s₀ ∈ condExpDomain e F := hs₀_eq ▸ hsD
  refine (mem_condExpRange_iff hF).mpr ⟨hsD, le_antisymm (hs₀_eq ▸ hExt_le) ?_⟩
  rw [hs₀_eq]
  refine hs₀_lub.2 fun s hs ↦ ?_
  calc s = condExpExtFun e F s := ((mem_condExpRange_iff hF).mp (hSR s hs)).2.symm
    _ ≤ condExpExtFun e F s₀ := condExpExtFun_mono hF
        (condExpRange_subset_condExpDomain hF (hSR s hs)) hs₀D (hs₀_lub.1 hs)

end RangeAPI

end RangeAndUniversalCompleteness

end PaperLib.RieszSpace
