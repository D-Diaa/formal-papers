module

public import PaperLib.Dynamics.LatticeDensity.ShiftSpace
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.MeasureTheory.Group.FoelnerFilter
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.DiscreteFoelner
import TauCeti.GroupTheory.Amenable.Sequence

/-!
# Discrete Følner Sequences, Upper Følner Density, and Uniform Density

Discrete Følner sequences `Dynamics.IsFolnerSeq` on `[AddCommGroup G]`, upper Følner density
$\overline{d}_{(\Phi_N)}(E)$, uniform density $d_U(E)$ (`Dynamics.HasUniformDensity`,
`Dynamics.uniformDensity`), and existence of discrete Følner sequences on every countable additive
abelian group via `TauCeti.Amenable.hasFoelnerSets`.

## Main declarations

- `Dynamics.IsFolnerSeq`, `Dynamics.isFolnerSeq_iff_ncard`, `Dynamics.isFolnerSeq_def`,
  `Dynamics.isFolnerSeq_iff_inter`, `Dynamics.isFolnerSeq_iff_add`,
  `Dynamics.isFolnerSeq_iff_inter_add`, `Dynamics.IsFolnerSeq.image_add`,
  `Dynamics.IsFolnerSeq.isAddFoelner`, `Dynamics.exists_isFolnerSeq_of_countable`,
  `Dynamics.not_isFolnerSeq_singleton_int`.
- `Dynamics.upperFolnerDensity`, `Dynamics.upperFolnerDensity_nonneg`,
  `Dynamics.upperFolnerDensity_le_one`, `Dynamics.upperFolnerDensity_mono`,
  `Dynamics.upperFolnerDensity_union_le`, `Dynamics.upperFolnerDensity_comp_le`,
  `Dynamics.upperFolnerDensity_shift_eq`, `Dynamics.IsFolnerSeq.upperFolnerDensity_vadd`,
  `Dynamics.IsFolnerSeq.upperFolnerDensity_sub_singleton`.
- `Dynamics.HasUniformDensity`, `Dynamics.uniformDensity`,
  `Dynamics.HasUniformDensity.upperFolnerDensity_biInter_ge`,
  `Dynamics.HasUniformDensity.iInter_sub_singleton_eq_one`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology symmDiff

namespace Dynamics

/-! ### 1. Discrete Følner Sequences on Additive Abelian Groups -/

section FolnerSeq

private lemma sub_singleton_eq_neg_vadd {G : Type*} [AddCommGroup G] (E : Set G) (g : G) :
    E - {g} = (-g) +ᵥ E := by
  ext x; simp only [Set.mem_sub, Set.mem_singleton_iff, Set.mem_vadd_set_iff_neg_vadd_mem,
    vadd_eq_add, neg_neg]
  exact ⟨fun ⟨y, hy, _, rfl, h⟩ ↦ by convert hy using 1; rw [← h]; abel,
    fun hx ↦ ⟨g + x, hx, g, rfl, add_sub_cancel_left g x⟩⟩

private lemma card_symmDiff_image_add_eq_sub {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (g : G) : (S ∆ S.image (· + g)).card = (S ∆ S.image (· - g)).card := by
  refine Finset.card_bij (fun x _ ↦ x - g) ?_ (fun _ _ _ _ h ↦ sub_left_inj.mp h) ?_
  · intro x hx; simp only [Finset.mem_symmDiff, Finset.mem_image] at hx ⊢
    rcases hx with ⟨hxS, hnot⟩ | ⟨⟨z, hzS, hzx⟩, hxnot⟩
    · exact Or.inr ⟨⟨x, hxS, rfl⟩, fun hx' ↦ hnot ⟨x - g, hx', sub_add_cancel x g⟩⟩
    · exact Or.inl ⟨by rwa [← hzx, add_sub_cancel_right],
        fun ⟨a, haS, haz⟩ ↦ hxnot ((sub_left_inj.mp haz) ▸ haS)⟩
  · intro y hy; simp only [Finset.mem_symmDiff, Finset.mem_image] at hy ⊢
    rcases hy with ⟨hyS, hynot⟩ | ⟨⟨x, hxS, rfl⟩, hynot⟩
    · exact ⟨y + g, Or.inr ⟨⟨y, hyS, rfl⟩, fun hm ↦ hynot ⟨y + g, hm, add_sub_cancel_right y g⟩⟩,
        add_sub_cancel_right y g⟩
    · exact ⟨x, Or.inl ⟨hxS, fun ⟨z, hzS, hzg⟩ ↦ hynot ((eq_sub_of_add_eq hzg) ▸ hzS)⟩, rfl⟩

private lemma card_inter_image_add_eq_sub {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (g : G) : (S ∩ S.image (· + g)).card = (S ∩ S.image (· - g)).card := by
  refine Finset.card_bij (fun x _ ↦ x - g) ?_ (fun _ _ _ _ h ↦ sub_left_inj.mp h) ?_
  · intro x hx; simp only [Finset.mem_inter, Finset.mem_image] at hx ⊢
    rcases hx with ⟨hxS, _, _, hzx⟩; exact ⟨by rwa [← hzx, add_sub_cancel_right], x, hxS, rfl⟩
  · intro y hy; simp only [Finset.mem_inter, Finset.mem_image] at hy ⊢
    rcases hy with ⟨hyS, x, hxS, hxy⟩; exact ⟨x, ⟨hxS, y, hyS, by rw [← hxy]; abel⟩, hxy⟩

private lemma card_symmDiff_image_div_eq {G : Type*} [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) (f : G → G) (hf : Function.Injective f) :
    (((S ∆ S.image f).card : ℝ) / (S.card : ℝ)) =
      2 * (1 - (((S ∩ S.image f).card : ℝ) / (S.card : ℝ))) := by
  let B := S.image f
  have hB : B.card = S.card := Finset.card_image_of_injective S hf
  have h1 := Finset.card_sdiff_add_card_inter S B
  have h2 := Finset.card_sdiff_add_card_inter B S; rw [Finset.inter_comm B S] at h2
  have hsd : (S ∆ B).card = (S \ B).card + (B \ S).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have hcard : (S ∆ S.image f).card = 2 * (S.card - (S ∩ S.image f).card) := by
    change (S ∆ B).card = 2 * (S.card - (S ∩ B).card); omega
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hle : (S ∩ S.image f).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
  rw [hcard]; push_cast [Nat.cast_sub hle]; field_simp [hpos.ne']

/-- A sequence `Φ : ℕ → Finset G` on an additive abelian group `G` is a **discrete Følner
sequence** if every `Φ N` is nonempty and $|(\Phi_N \triangle (\Phi_N - g))| / |\Phi_N| \to 0$
for every `g : G`. -/
def IsFolnerSeq {G : Type*} [AddCommGroup G] (Φ : ℕ → Finset G) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧ ∀ g : G, Tendsto
    (fun N ↦ ((((Φ N : Set G) ∆ ((· - g) '' (Φ N : Set G))).ncard : ℝ) / ((Φ N).card : ℝ)))
    atTop (𝓝 0)

/-- Decidability-free characterization of `Dynamics.IsFolnerSeq` via `Set.ncard`. -/
theorem isFolnerSeq_iff_ncard {G : Type*} [AddCommGroup G] (Φ : ℕ → Finset G) :
    IsFolnerSeq Φ ↔ (∀ N, (Φ N).Nonempty) ∧ ∀ g : G, Tendsto
      (fun N ↦ ((((Φ N : Set G) ∆ ((· - g) '' (Φ N : Set G))).ncard : ℝ) / ((Φ N).card : ℝ)))
      atTop (𝓝 0) := Iff.rfl

/-- Definitional characterization of `Dynamics.IsFolnerSeq` under `[DecidableEq G]`. -/
theorem isFolnerSeq_def {G : Type*} [AddCommGroup G] [DecidableEq G] (Φ : ℕ → Finset G) :
    IsFolnerSeq Φ ↔ (∀ N, (Φ N).Nonempty) ∧ ∀ g : G, Tendsto
      (fun N ↦ (((Φ N ∆ (Φ N).image (· - g)).card : ℝ) / ((Φ N).card : ℝ))) atTop (𝓝 0) := by
  rw [isFolnerSeq_iff_ncard]; refine and_congr_right fun _ ↦ forall_congr' fun g ↦ ?_
  have hc : ∀ N, ((((Φ N : Set G) ∆ ((· - g) '' (Φ N : Set G))).ncard : ℝ) / ((Φ N).card : ℝ)) =
      (((Φ N ∆ (Φ N).image (· - g)).card : ℝ) / ((Φ N).card : ℝ)) := fun N ↦ by
    rw [← Finset.coe_image, ← Finset.coe_symmDiff, Set.ncard_coe_finset]
  simp_rw [hc]

/-- Characterization of `Dynamics.IsFolnerSeq` via $|\Phi_N \cap (\Phi_N - g)| / |\Phi_N| \to 1$.
-/
theorem isFolnerSeq_iff_inter {G : Type*} [AddCommGroup G] [DecidableEq G] (Φ : ℕ → Finset G) :
    IsFolnerSeq Φ ↔ (∀ N, (Φ N).Nonempty) ∧ ∀ g : G, Tendsto
      (fun N ↦ (((Φ N ∩ (Φ N).image (· - g)).card : ℝ) / ((Φ N).card : ℝ))) atTop (𝓝 1) := by
  rw [isFolnerSeq_def]; refine and_congr_right fun hne ↦ forall_congr' fun g ↦ ?_
  have heq : (fun N ↦ (((Φ N ∆ (Φ N).image (· - g)).card : ℝ) / ((Φ N).card : ℝ))) =
      fun N ↦ 2 * (1 - (((Φ N ∩ (Φ N).image (· - g)).card : ℝ) / ((Φ N).card : ℝ))) := by
    ext N; exact card_symmDiff_image_div_eq (hne N) (· - g) fun _ _ h ↦ sub_left_inj.mp h
  rw [heq]; constructor
  · intro h
    have h1 : Tendsto (fun N ↦ 1 - (((Φ N ∩ (Φ N).image (· - g)).card : ℝ) / ((Φ N).card : ℝ)))
        atTop (𝓝 0) := by simpa using h.const_mul (1 / 2 : ℝ)
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    simpa only [sub_sub_cancel, sub_zero] using h2
  · intro h; simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h).const_mul (2 : ℝ)

/-- Characterization of `Dynamics.IsFolnerSeq` using positive shifts $\Phi_N + g$. -/
theorem isFolnerSeq_iff_add {G : Type*} [AddCommGroup G] [DecidableEq G] (Φ : ℕ → Finset G) :
    IsFolnerSeq Φ ↔ (∀ N, (Φ N).Nonempty) ∧ ∀ g : G, Tendsto
      (fun N ↦ (((Φ N ∆ (Φ N).image (· + g)).card : ℝ) / ((Φ N).card : ℝ))) atTop (𝓝 0) := by
  rw [isFolnerSeq_def]; refine and_congr_right fun _ ↦ forall_congr' fun g ↦ ?_
  simp_rw [card_symmDiff_image_add_eq_sub]

/-- Characterization of `Dynamics.IsFolnerSeq` via $|\Phi_N \cap (\Phi_N + g)| / |\Phi_N| \to 1$.
-/
theorem isFolnerSeq_iff_inter_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (Φ : ℕ → Finset G) : IsFolnerSeq Φ ↔ (∀ N, (Φ N).Nonempty) ∧ ∀ g : G, Tendsto
      (fun N ↦ (((Φ N ∩ (Φ N).image (· + g)).card : ℝ) / ((Φ N).card : ℝ))) atTop (𝓝 1) := by
  rw [isFolnerSeq_iff_inter]; refine and_congr_right fun _ ↦ forall_congr' fun g ↦ ?_
  simp_rw [card_inter_image_add_eq_sub]

namespace IsFolnerSeq

variable {G : Type*} [AddCommGroup G] {Φ : ℕ → Finset G}

/-- Every term of a discrete Følner sequence is nonempty. -/
theorem nonempty (hΦ : IsFolnerSeq Φ) (N : ℕ) : (Φ N).Nonempty := hΦ.1 N

/-- Every term of a discrete Følner sequence has strictly positive cardinality. -/
theorem card_pos (hΦ : IsFolnerSeq Φ) (N : ℕ) : 0 < (Φ N).card := (hΦ.nonempty N).card_pos

/-- Relative symmetric-difference decay under negative shifts `· - g`. -/
theorem tendsto_symmDiff_sub [DecidableEq G] (hΦ : IsFolnerSeq Φ) (g : G) :
    Tendsto (fun N ↦ (((Φ N ∆ (Φ N).image (· - g)).card : ℝ) / ((Φ N).card : ℝ))) atTop (𝓝 0) :=
  ((isFolnerSeq_def Φ).mp hΦ).2 g

/-- Relative symmetric-difference decay under positive shifts `· + g`. -/
theorem tendsto_symmDiff_add [DecidableEq G] (hΦ : IsFolnerSeq Φ) (g : G) :
    Tendsto (fun N ↦ (((Φ N ∆ (Φ N).image (· + g)).card : ℝ) / ((Φ N).card : ℝ))) atTop (𝓝 0) :=
  ((isFolnerSeq_iff_add Φ).mp hΦ).2 g

/-- Relative overlap convergence under negative shifts `· - g`. -/
theorem tendsto_inter_sub [DecidableEq G] (hΦ : IsFolnerSeq Φ) (g : G) :
    Tendsto (fun N ↦ (((Φ N ∩ (Φ N).image (· - g)).card : ℝ) / ((Φ N).card : ℝ))) atTop (𝓝 1) :=
  ((isFolnerSeq_iff_inter Φ).mp hΦ).2 g

/-- Relative overlap convergence under positive shifts `· + g`. -/
theorem tendsto_inter_add [DecidableEq G] (hΦ : IsFolnerSeq Φ) (g : G) :
    Tendsto (fun N ↦ (((Φ N ∩ (Φ N).image (· + g)).card : ℝ) / ((Φ N).card : ℝ))) atTop (𝓝 1) :=
  ((isFolnerSeq_iff_inter_add Φ).mp hΦ).2 g

/-- Reindexing a discrete Følner sequence by any map tending to infinity preserves `IsFolnerSeq`.
-/
theorem comp_tendsto (hΦ : IsFolnerSeq Φ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    IsFolnerSeq (Φ ∘ φ) := ⟨fun n ↦ hΦ.nonempty (φ n), fun g ↦ (hΦ.2 g).comp hφ⟩

/-- Shifting each term of a discrete Følner sequence by `a : ℕ → G` preserves `IsFolnerSeq`. -/
theorem image_add [DecidableEq G] (hΦ : IsFolnerSeq Φ) (a : ℕ → G) :
    IsFolnerSeq (fun N ↦ (Φ N).image (· + a N)) := by
  rw [isFolnerSeq_def]
  refine ⟨fun N ↦ (hΦ.nonempty N).image _, fun g ↦ (hΦ.tendsto_symmDiff_sub g).congr fun N ↦ ?_⟩
  have hinj : Function.Injective (fun x : G ↦ x + a N) := add_left_injective (a N)
  have himg : ((Φ N).image (· + a N)).image (· - g) = ((Φ N).image (· - g)).image (· + a N) := by
    ext y; simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x - g, ⟨x, hx, rfl⟩, by rw [← hxy]; abel⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x + a N, ⟨x, hx, rfl⟩, by rw [← hxy]; abel⟩⟩
  rw [himg, ← Finset.image_symmDiff _ _ hinj,
    Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj]

/-- Bridge to Mathlib's `IsAddFoelner` with counting measure on the discrete space `⊤`. -/
theorem isAddFoelner (hΦ : IsFolnerSeq Φ) :
    let _ : MeasurableSpace G := ⊤
    IsAddFoelner G Measure.count atTop (fun N ↦ (Φ N : Set G)) := by
  classical
  let _ : MeasurableSpace G := ⊤
  refine ⟨Eventually.of_forall fun _ ↦ trivial,
    Eventually.of_forall fun N ↦ by simp [(hΦ.nonempty N).ne_empty],
    Eventually.of_forall fun _ ↦ by simp, fun g ↦ ?_⟩
  have hof := ENNReal.tendsto_ofReal (hΦ.tendsto_symmDiff_add (-g)); rw [ENNReal.ofReal_zero] at hof
  refine hof.congr fun N ↦ ?_
  have hcoe : (g +ᵥ (Φ N : Set G)) = (((Φ N).image (· + g) : Finset G) : Set G) := by
    ext y; simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm]
  have himg_eq : (Φ N).image (· + (-g)) = (Φ N).image (· - g) := by ext y; simp [sub_eq_add_neg]
  rw [hcoe, ← Finset.coe_symmDiff, Measure.count_apply_finset, Measure.count_apply_finset,
    ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (hΦ.card_pos N)),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, himg_eq, ← card_symmDiff_image_add_eq_sub,
    symmDiff_comm]

end IsFolnerSeq

/-- Every countable additive abelian group admits a discrete Følner sequence. -/
theorem exists_isFolnerSeq_of_countable (G : Type*) [AddCommGroup G] [Countable G] :
    ∃ Φ : ℕ → Finset G, IsFolnerSeq Φ := by
  classical
  let _ : TopologicalSpace (Multiplicative G) := ⊥
  have _ : DiscreteTopology (Multiplicative G) := ⟨rfl⟩
  have _ : IsTopologicalGroup (Multiplicative G) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have _ : Countable (Multiplicative G) := Countable.of_equiv G Multiplicative.ofAdd
  obtain ⟨F, hne, hlim⟩ := TauCeti.hasFoelnerSets_iff_exists_seq.mp
    (TauCeti.Amenable.hasFoelnerSets (G := Multiplicative G))
  let e : Multiplicative G ↪ G := Multiplicative.toAdd.toEmbedding
  refine ⟨fun N ↦ (F N).map e, fun N ↦ (hne N).map, fun g ↦ ?_⟩
  refine (hlim (Multiplicative.ofAdd (-g))).congr fun N ↦ ?_
  have hinj : Function.Injective (e : Multiplicative G → G) := Multiplicative.toAdd.injective
  have himg : (· - g) '' (e '' (F N : Set (Multiplicative G))) =
      e '' (Multiplicative.ofAdd (-g) • (F N : Set (Multiplicative G))) := by
    ext y; simp only [Set.mem_image, Finset.mem_coe, Set.mem_smul_set, smul_eq_mul]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨Multiplicative.ofAdd (-g) * x, ⟨x, hx, rfl⟩, by
        rw [← hxy]; simp [e, toAdd_mul, sub_eq_add_neg, add_comm]⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨e x, ⟨x, hx, rfl⟩, by
        rw [← hxy]; simp [e, toAdd_mul, sub_eq_add_neg, add_comm]⟩⟩
  rw [Finset.coe_map, himg, ← Set.image_symmDiff hinj, symmDiff_comm,
    Set.ncard_image_of_injective _ hinj, ← Finset.coe_smul_finset, ← Finset.coe_symmDiff,
    Set.ncard_coe_finset, Finset.card_map]

/-- Negative witness: the constant singleton sequence `{0}` on `ℤ` is not a discrete Følner
sequence. -/
theorem not_isFolnerSeq_singleton_int : ¬ IsFolnerSeq (fun _ : ℕ ↦ ({0} : Finset ℤ)) := by
  intro h
  have hconst : (fun _ : ℕ ↦ (((({0} : Finset ℤ) ∆ ({0} : Finset ℤ).image (· - 1)).card : ℝ) /
      (({0} : Finset ℤ).card : ℝ))) = fun _ ↦ (2 : ℝ) := by
    ext N; have hsd : ({0} : Finset ℤ) ∆ ({0} : Finset ℤ).image (· - 1) = {0, -1} := by decide
    rw [hsd]; norm_num
  have h1 := h.tendsto_symmDiff_sub (1 : ℤ); rw [hconst] at h1
  exact absurd (tendsto_nhds_unique h1 tendsto_const_nhds) (by norm_num)

end FolnerSeq

/-! ### 2. Upper Følner Density and Uniform Density -/

section UpperFolnerDensity

private lemma ncard_ratio_nonneg {G : Type*} (S : Finset G) (E : Set G) :
    0 ≤ ((E ∩ (S : Set G)).ncard : ℝ) / (S.card : ℝ) := by positivity

private lemma ncard_ratio_le_one {G : Type*} (S : Finset G) (E : Set G) :
    ((E ∩ (S : Set G)).ncard : ℝ) / (S.card : ℝ) ≤ 1 := by
  by_cases hS : S.Nonempty
  · rw [div_le_one (Nat.cast_pos.mpr hS.card_pos)]
    exact_mod_cast (Set.ncard_le_ncard Set.inter_subset_right S.finite_toSet).trans_eq
      (Set.ncard_coe_finset S)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS; simp [hS]

private lemma isBoundedUnder_ncardRatio {G : Type*} (Φ : ℕ → Finset G) (E : Set G) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun N ↦ ((E ∩ (Φ N : Set G)).ncard : ℝ) / ((Φ N).card : ℝ)) :=
  isBoundedUnder_of ⟨1, fun N ↦ ncard_ratio_le_one (Φ N) E⟩

private lemma isCoboundedUnder_ncardRatio {G : Type*} (Φ : ℕ → Finset G) (E : Set G) :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun N ↦ ((E ∩ (Φ N : Set G)).ncard : ℝ) / ((Φ N).card : ℝ)) :=
  isCoboundedUnder_le_of_le atTop fun N ↦ ncard_ratio_nonneg (Φ N) E

/-- The **upper Følner density** of $E \subseteq G$ along `Φ : ℕ → Finset G`:
$\overline{d}_{(\Phi_N)}(E) = \limsup_{N \to \infty} |E \cap \Phi_N| / |\Phi_N|$. -/
noncomputable def upperFolnerDensity {G : Type*} (Φ : ℕ → Finset G) (E : Set G) : ℝ :=
  Filter.limsup (fun N ↦ ((E ∩ (Φ N : Set G)).ncard : ℝ) / ((Φ N).card : ℝ)) atTop

/-- Decidability-free formula for `Dynamics.upperFolnerDensity` via `Set.ncard`. -/
theorem upperFolnerDensity_eq_ncard {G : Type*} (Φ : ℕ → Finset G) (E : Set G) :
    upperFolnerDensity Φ E =
      Filter.limsup (fun N ↦ ((E ∩ (Φ N : Set G)).ncard : ℝ) / ((Φ N).card : ℝ)) atTop := rfl

/-- Definitional formula for `Dynamics.upperFolnerDensity` under `[DecidablePred (· ∈ E)]`. -/
theorem upperFolnerDensity_def {G : Type*} (Φ : ℕ → Finset G) (E : Set G)
    [DecidablePred (· ∈ E)] : upperFolnerDensity Φ E =
      Filter.limsup (fun N ↦ (((Φ N).filter (· ∈ E)).card : ℝ) / ((Φ N).card : ℝ)) atTop := by
  rw [upperFolnerDensity_eq_ncard]; congr 1; ext N
  have hs : E ∩ (Φ N : Set G) = (((Φ N).filter (· ∈ E) : Finset G) : Set G) := by
    ext x; simp [and_comm]
  rw [hs, Set.ncard_coe_finset]

/-- Upper Følner density is nonnegative for every `Φ` and `E`. -/
theorem upperFolnerDensity_nonneg {G : Type*} (Φ : ℕ → Finset G) (E : Set G) :
    0 ≤ upperFolnerDensity Φ E :=
  le_limsup_of_frequently_le (Frequently.of_forall fun N ↦ ncard_ratio_nonneg (Φ N) E)
    (isBoundedUnder_ncardRatio Φ E)

/-- Upper Følner density is at most `1` for every `Φ` and `E`. -/
theorem upperFolnerDensity_le_one {G : Type*} (Φ : ℕ → Finset G) (E : Set G) :
    upperFolnerDensity Φ E ≤ 1 :=
  limsup_le_of_le (isCoboundedUnder_ncardRatio Φ E)
    (Eventually.of_forall fun N ↦ ncard_ratio_le_one (Φ N) E)

/-- Monotonicity of upper Følner density under set inclusion. -/
theorem upperFolnerDensity_mono {G : Type*} (Φ : ℕ → Finset G) {E₁ E₂ : Set G} (h : E₁ ⊆ E₂) :
    upperFolnerDensity Φ E₁ ≤ upperFolnerDensity Φ E₂ :=
  limsup_le_limsup (Eventually.of_forall fun N ↦ div_le_div_of_nonneg_right
    (by
      have hle := Set.ncard_le_ncard (Set.inter_subset_inter_left (Φ N : Set G) h)
        ((Φ N).finite_toSet.subset Set.inter_subset_right)
      exact_mod_cast hle) (Nat.cast_nonneg _))
    (isCoboundedUnder_ncardRatio Φ E₁) (isBoundedUnder_ncardRatio Φ E₂)

/-- The empty set has upper Følner density `0`. -/
@[simp, grind =]
theorem upperFolnerDensity_empty {G : Type*} (Φ : ℕ → Finset G) :
    upperFolnerDensity Φ ∅ = 0 := by rw [upperFolnerDensity_eq_ncard]; simp

/-- If `Φ N` is eventually nonempty, then `Set.univ` has upper Følner density `1`. -/
theorem upperFolnerDensity_univ_of_eventually_nonempty {G : Type*} {Φ : ℕ → Finset G}
    (hΦ : ∀ᶠ N in atTop, (Φ N).Nonempty) : upperFolnerDensity Φ Set.univ = 1 := by
  rw [upperFolnerDensity_eq_ncard]
  have hev : (fun N ↦ (((Set.univ : Set G) ∩ (Φ N : Set G)).ncard : ℝ) / ((Φ N).card : ℝ)) =ᶠ[atTop]
      fun _ ↦ (1 : ℝ) := hΦ.mono fun N hN ↦ by
    dsimp only
    rw [Set.univ_inter, Set.ncard_coe_finset, div_self (Nat.cast_pos.mpr hN.card_pos).ne']
  rw [limsup_congr hev, limsup_const]

/-- Along any discrete Følner sequence, `Set.univ` has upper Følner density `1`. -/
theorem IsFolnerSeq.upperFolnerDensity_univ {G : Type*} [AddCommGroup G] {Φ : ℕ → Finset G}
    (hΦ : IsFolnerSeq Φ) : upperFolnerDensity Φ Set.univ = 1 :=
  upperFolnerDensity_univ_of_eventually_nonempty (Eventually.of_forall hΦ.nonempty)

/-- Finite subadditivity of upper Følner density. -/
theorem upperFolnerDensity_union_le {G : Type*} (Φ : ℕ → Finset G) (E₁ E₂ : Set G) :
    upperFolnerDensity Φ (E₁ ∪ E₂) ≤ upperFolnerDensity Φ E₁ + upperFolnerDensity Φ E₂ := by
  have hle : ∀ N, (((E₁ ∪ E₂) ∩ (Φ N : Set G)).ncard : ℝ) / ((Φ N).card : ℝ) ≤
      ((E₁ ∩ (Φ N : Set G)).ncard : ℝ) / ((Φ N).card : ℝ) +
        ((E₂ ∩ (Φ N : Set G)).ncard : ℝ) / ((Φ N).card : ℝ) := fun N ↦ by
    rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [Set.union_inter_distrib_right]; exact_mod_cast Set.ncard_union_le _ _
  calc upperFolnerDensity Φ (E₁ ∪ E₂)
      ≤ Filter.limsup (fun N ↦ ((E₁ ∩ (Φ N : Set G)).ncard : ℝ) / ((Φ N).card : ℝ) +
          ((E₂ ∩ (Φ N : Set G)).ncard : ℝ) / ((Φ N).card : ℝ)) atTop :=
        limsup_le_limsup (Eventually.of_forall hle) (isCoboundedUnder_ncardRatio Φ (E₁ ∪ E₂))
          (isBoundedUnder_of ⟨2, fun N ↦ by
            linarith [ncard_ratio_le_one (Φ N) E₁, ncard_ratio_le_one (Φ N) E₂]⟩)
    _ ≤ upperFolnerDensity Φ E₁ + upperFolnerDensity Φ E₂ :=
        limsup_add_le (isBoundedUnder_of ⟨0, fun N ↦ ncard_ratio_nonneg (Φ N) E₁⟩)
          (isBoundedUnder_ncardRatio Φ E₁) (isCoboundedUnder_ncardRatio Φ E₂)
          (isBoundedUnder_ncardRatio Φ E₂)

/-- Adding a set of zero upper Følner density preserves upper Følner density. -/
theorem upperFolnerDensity_union_eq_left_of_eq_zero {G : Type*} (Φ : ℕ → Finset G) (E : Set G)
    {F : Set G} (hF : upperFolnerDensity Φ F = 0) :
    upperFolnerDensity Φ (E ∪ F) = upperFolnerDensity Φ E :=
  le_antisymm ((upperFolnerDensity_union_le Φ E F).trans_eq (by rw [hF, add_zero]))
    (upperFolnerDensity_mono Φ subset_union_left)

/-- Passing to a reindexing tending to infinity can only decrease upper Følner density. -/
theorem upperFolnerDensity_comp_le {G : Type*} (Φ : ℕ → Finset G) (E : Set G)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    upperFolnerDensity (Φ ∘ φ) E ≤ upperFolnerDensity Φ E :=
  limsup_le_limsup_of_le hφ (isCoboundedUnder_ncardRatio (Φ ∘ φ) E) (isBoundedUnder_ncardRatio Φ E)

/-- Shifting indices by a constant offset preserves upper Følner density. -/
theorem upperFolnerDensity_shift_eq {G : Type*} (Φ : ℕ → Finset G) (E : Set G) (K : ℕ) :
    upperFolnerDensity (fun N ↦ Φ (N + K)) E = upperFolnerDensity Φ E := by
  refine le_antisymm (upperFolnerDensity_comp_le Φ E (tendsto_add_atTop_nat K)) ?_
  let r : ℕ → ℝ := fun N ↦ ((E ∩ (Φ N : Set G)).ncard : ℝ) / ((Φ N).card : ℝ)
  have hev : r =ᶠ[atTop] fun N ↦ r ((N - K) + K) :=
    (eventually_ge_atTop K).mono fun N hN ↦ by dsimp [r]; rw [Nat.sub_add_cancel hN]
  have hsub : Tendsto (fun N : ℕ ↦ N - K) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + K, fun _ hn ↦ by omega⟩
  rw [upperFolnerDensity_eq_ncard, upperFolnerDensity_eq_ncard, limsup_congr hev]
  exact limsup_le_limsup_of_le hsub (isCoboundedUnder_ncardRatio (fun N ↦ Φ (N - K + K)) E)
    (isBoundedUnder_ncardRatio (fun N ↦ Φ (N + K)) E)

lemma abs_ncardRatio_vadd_sub_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) (g : G) (E : Set G) :
    |(((g +ᵥ E) ∩ (S : Set G)).ncard : ℝ) / (S.card : ℝ) -
        ((E ∩ (S : Set G)).ncard : ℝ) / (S.card : ℝ)| ≤
      (((S ∆ S.image (· - g)).card : ℝ) / (S.card : ℝ)) := by
  classical
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hinj : Function.Injective (fun x : G ↦ x - g) := fun _ _ h ↦ sub_left_inj.mp h
  have h1 : (((g +ᵥ E) ∩ (S : Set G)).ncard) = (E ∩ ((S.image (· - g) : Finset G) : Set G)).ncard :=
    by
      have heq : (· - g) '' ((g +ᵥ E) ∩ (S : Set G)) =
          E ∩ ((S.image (· - g) : Finset G) : Set G) := by
        ext y; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem,
          vadd_eq_add, Finset.mem_coe, Finset.mem_image]
        exact ⟨fun ⟨x, ⟨hxE, hxS⟩, hxy⟩ ↦ ⟨by convert hxE using 1; rw [← hxy]; abel, ⟨x, hxS, hxy⟩⟩,
          fun ⟨hyE, x, hxS, hxy⟩ ↦ ⟨x, ⟨by convert hyE using 1; rw [← hxy]; abel, hxS⟩, hxy⟩⟩
      rw [← heq, Set.ncard_image_of_injective _ hinj]
  let A := (S.image (· - g)).filter (· ∈ E); let B := S.filter (· ∈ E)
  have hA : (E ∩ ((S.image (· - g) : Finset G) : Set G)).ncard = A.card := by
    have hs : E ∩ ((S.image (· - g) : Finset G) : Set G) = (A : Set G) := by
      ext x; simp [A, and_comm]
    rw [hs, Set.ncard_coe_finset]
  have hB : (E ∩ (S : Set G)).ncard = B.card := by
    have hs : E ∩ (S : Set G) = (B : Set G) := by ext x; simp [B, and_comm]
    rw [hs, Set.ncard_coe_finset]
  have hAB : A.card ≤ B.card + (S ∆ S.image (· - g)).card :=
    (Finset.card_le_card fun x hx ↦ by
      rw [Finset.mem_filter] at hx
      by_cases hxS : x ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS, hx.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inr ⟨hx.1, hxS⟩))).trans
      (Finset.card_union_le _ _)
  have hBA : B.card ≤ A.card + (S ∆ S.image (· - g)).card :=
    (Finset.card_le_card fun x hx ↦ by
      rw [Finset.mem_filter] at hx
      by_cases hxI : x ∈ S.image (· - g)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxI, hx.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨hx.1, hxI⟩))).trans
      (Finset.card_union_le _ _)
  rw [h1, hA, hB, ← sub_div, abs_div, abs_of_pos hpos]
  refine div_le_div_of_nonneg_right (abs_le.mpr ?_) hpos.le
  have h1r : (A.card : ℝ) ≤ (B.card : ℝ) + ((S ∆ S.image (· - g)).card : ℝ) := by exact_mod_cast hAB
  have h2r : (B.card : ℝ) ≤ (A.card : ℝ) + ((S ∆ S.image (· - g)).card : ℝ) := by exact_mod_cast hBA
  exact ⟨by linarith, by linarith⟩

private lemma limsup_eq_of_abs_sub_tendsto_zero {u v : ℕ → ℝ}
    (hbu : IsBoundedUnder (· ≤ ·) atTop u) (hcu : IsCoboundedUnder (· ≤ ·) atTop u)
    (hgu : IsBoundedUnder (· ≥ ·) atTop u) (hbv : IsBoundedUnder (· ≤ ·) atTop v)
    (hcv : IsCoboundedUnder (· ≤ ·) atTop v) (hgv : IsBoundedUnder (· ≥ ·) atTop v)
    (hdiff : Tendsto (fun N ↦ |u N - v N|) atTop (𝓝 0)) :
    Filter.limsup u atTop = Filter.limsup v atTop := by
  have hle : ∀ a b : ℕ → ℝ, IsCoboundedUnder (· ≤ ·) atTop a → IsBoundedUnder (· ≤ ·) atTop b →
      IsBoundedUnder (· ≥ ·) atTop b → Tendsto (fun N ↦ |a N - b N|) atTop (𝓝 0) →
      Filter.limsup a atTop ≤ Filter.limsup b atTop := fun a b hca hbb hbg hlim ↦ by
    have hadd := limsup_add_le hbg hbb
      (isCoboundedUnder_le_of_le atTop fun _ ↦ abs_nonneg _) hlim.isBoundedUnder_le
    rw [hlim.limsup_eq, add_zero] at hadd
    obtain ⟨M, hM⟩ := hbb; obtain ⟨K, hK⟩ := hlim.isBoundedUnder_le
    refine (limsup_le_limsup (Eventually.of_forall fun N ↦ by
        dsimp only [Pi.add_apply]; linarith [le_abs_self (a N - b N)])
      hca ⟨M + K, eventually_map.mpr ?_⟩).trans hadd
    filter_upwards [eventually_map.mp hM, eventually_map.mp hK] with N hNM hNK
    dsimp only [Pi.add_apply]; linarith
  exact le_antisymm (hle u v hcu hbv hgv hdiff)
    (hle v u hcv hbu hgu (by simpa [abs_sub_comm] using hdiff))

/-- Translation invariance of upper Følner density along any discrete Følner sequence:
$\overline{d}_{(\Phi_N)}(g + E) = \overline{d}_{(\Phi_N)}(E)$. -/
theorem IsFolnerSeq.upperFolnerDensity_vadd {G : Type*} [AddCommGroup G] {Φ : ℕ → Finset G}
    (hΦ : IsFolnerSeq Φ) (g : G) (E : Set G) :
    upperFolnerDensity Φ (g +ᵥ E) = upperFolnerDensity Φ E := by
  classical
  have hdiff : Tendsto (fun N ↦ |(((g +ᵥ E) ∩ (Φ N : Set G)).ncard : ℝ) / ((Φ N).card : ℝ) -
      ((E ∩ (Φ N : Set G)).ncard : ℝ) / ((Φ N).card : ℝ)|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun N ↦ abs_ncardRatio_vadd_sub_le (hΦ.nonempty N) g E) (hΦ.tendsto_symmDiff_sub g)
  exact limsup_eq_of_abs_sub_tendsto_zero
    (isBoundedUnder_ncardRatio Φ (g +ᵥ E)) (isCoboundedUnder_ncardRatio Φ (g +ᵥ E))
    (isBoundedUnder_of ⟨0, fun N ↦ ncard_ratio_nonneg (Φ N) (g +ᵥ E)⟩)
    (isBoundedUnder_ncardRatio Φ E) (isCoboundedUnder_ncardRatio Φ E)
    (isBoundedUnder_of ⟨0, fun N ↦ ncard_ratio_nonneg (Φ N) E⟩) hdiff

/-- Difference-shift translation invariance of upper Følner density along any discrete Følner
sequence: $\overline{d}_{(\Phi_N)}(E - \{g\}) = \overline{d}_{(\Phi_N)}(E)$. -/
theorem IsFolnerSeq.upperFolnerDensity_sub_singleton {G : Type*} [AddCommGroup G]
    {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ) (g : G) (E : Set G) :
    upperFolnerDensity Φ (E - {g}) = upperFolnerDensity Φ E := by
  rw [sub_singleton_eq_neg_vadd]; exact hΦ.upperFolnerDensity_vadd (-g) E

/-- If the Følner density ratios converge to `δ`, then `upperFolnerDensity Φ E = δ`. -/
theorem upperFolnerDensity_eq_of_tendsto {G : Type*} {Φ : ℕ → Finset G} (E : Set G)
    [DecidablePred (· ∈ E)] {δ : ℝ} (hlim : Tendsto
      (fun N ↦ (((Φ N).filter (· ∈ E)).card : ℝ) / ((Φ N).card : ℝ)) atTop (𝓝 δ)) :
    upperFolnerDensity Φ E = δ := by rw [upperFolnerDensity_def, hlim.limsup_eq]

end UpperFolnerDensity

section UniformDensity

variable {G : Type*} [AddCommGroup G]

/-- A subset $E \subseteq G$ has **uniform density** $\delta \ge 0$ if along every discrete Følner
sequence `Φ`, $\lim_{N \to \infty} |E \cap \Phi_N| / |\Phi_N| = \delta$. -/
def HasUniformDensity (E : Set G) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ Φ : ℕ → Finset G, IsFolnerSeq Φ →
    Tendsto (fun N ↦ ((E ∩ (Φ N : Set G)).ncard : ℝ) / ((Φ N).card : ℝ)) atTop (𝓝 δ)

/-- Decidability-free characterization of `Dynamics.HasUniformDensity` via `Set.ncard`. -/
theorem hasUniformDensity_iff_ncard (E : Set G) (δ : ℝ) :
    HasUniformDensity E δ ↔ 0 ≤ δ ∧ ∀ Φ : ℕ → Finset G, IsFolnerSeq Φ →
      Tendsto (fun N ↦ ((E ∩ (Φ N : Set G)).ncard : ℝ) / ((Φ N).card : ℝ)) atTop (𝓝 δ) := Iff.rfl

/-- Definitional characterization of `Dynamics.HasUniformDensity` under `[DecidablePred (· ∈ E)]`.
-/
theorem hasUniformDensity_def (E : Set G) (δ : ℝ) [DecidablePred (· ∈ E)] :
    HasUniformDensity E δ ↔ 0 ≤ δ ∧ ∀ Φ : ℕ → Finset G, IsFolnerSeq Φ →
      Tendsto (fun N ↦ (((Φ N).filter (· ∈ E)).card : ℝ) / ((Φ N).card : ℝ)) atTop (𝓝 δ) := by
  rw [hasUniformDensity_iff_ncard]; refine and_congr_right fun _ ↦ forall₂_congr fun Φ _ ↦ ?_
  have hc : ∀ N, ((E ∩ (Φ N : Set G)).ncard : ℝ) / ((Φ N).card : ℝ) =
      (((Φ N).filter (· ∈ E)).card : ℝ) / ((Φ N).card : ℝ) := fun N ↦ by
    have hs : E ∩ (Φ N : Set G) = (((Φ N).filter (· ∈ E) : Finset G) : Set G) := by
      ext x; simp [and_comm]
    rw [hs, Set.ncard_coe_finset]
  simp_rw [hc]

namespace HasUniformDensity

/-- Any uniform density is nonnegative. -/
theorem nonneg {E : Set G} {δ : ℝ} (hE : HasUniformDensity E δ) : 0 ≤ δ := hE.1

/-- Convergence of Følner ratios along any discrete Følner sequence. -/
theorem tendsto {E : Set G} {δ : ℝ} (hE : HasUniformDensity E δ) [DecidablePred (· ∈ E)]
    {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ) :
    Tendsto (fun N ↦ (((Φ N).filter (· ∈ E)).card : ℝ) / ((Φ N).card : ℝ)) atTop (𝓝 δ) :=
  ((hasUniformDensity_def E δ).mp hE).2 Φ hΦ

/-- Along any discrete Følner sequence, `upperFolnerDensity Φ E` equals the uniform density. -/
theorem upperFolnerDensity_eq {E : Set G} {δ : ℝ} (hE : HasUniformDensity E δ)
    {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ) : upperFolnerDensity Φ E = δ := (hE.2 Φ hΦ).limsup_eq

/-- Uniqueness of uniform density whenever `G` admits at least one discrete Følner sequence. -/
theorem unique_of_existsFolnerSeq (hG : ∃ Φ : ℕ → Finset G, IsFolnerSeq Φ)
    {E : Set G} {δ₁ δ₂ : ℝ} (h₁ : HasUniformDensity E δ₁) (h₂ : HasUniformDensity E δ₂) :
    δ₁ = δ₂ := by obtain ⟨Φ, hΦ⟩ := hG; exact tendsto_nhds_unique (h₁.2 Φ hΦ) (h₂.2 Φ hΦ)

/-- Uniqueness of uniform density on any countable additive abelian group. -/
theorem unique [Countable G] {E : Set G} {δ₁ δ₂ : ℝ}
    (h₁ : HasUniformDensity E δ₁) (h₂ : HasUniformDensity E δ₂) : δ₁ = δ₂ :=
  unique_of_existsFolnerSeq (exists_isFolnerSeq_of_countable G) h₁ h₂

/-- Whenever `G` admits a discrete Følner sequence, every uniform density satisfies `δ ≤ 1`. -/
theorem le_one_of_existsFolnerSeq (hG : ∃ Φ : ℕ → Finset G, IsFolnerSeq Φ)
    {E : Set G} {δ : ℝ} (hE : HasUniformDensity E δ) : δ ≤ 1 := by
  obtain ⟨Φ, hΦ⟩ := hG; rw [← hE.upperFolnerDensity_eq hΦ]; exact upperFolnerDensity_le_one Φ E

/-- On any countable additive abelian group, every uniform density satisfies `δ ≤ 1`. -/
theorem le_one [Countable G] {E : Set G} {δ : ℝ} (hE : HasUniformDensity E δ) : δ ≤ 1 :=
  le_one_of_existsFolnerSeq (exists_isFolnerSeq_of_countable G) hE

/-- Monotonicity of uniform density whenever `G` admits a discrete Følner sequence. -/
theorem mono_of_existsFolnerSeq (hG : ∃ Φ : ℕ → Finset G, IsFolnerSeq Φ)
    {E₁ E₂ : Set G} (hsub : E₁ ⊆ E₂) {δ₁ δ₂ : ℝ}
    (h₁ : HasUniformDensity E₁ δ₁) (h₂ : HasUniformDensity E₂ δ₂) : δ₁ ≤ δ₂ := by
  obtain ⟨Φ, hΦ⟩ := hG; rw [← h₁.upperFolnerDensity_eq hΦ, ← h₂.upperFolnerDensity_eq hΦ]
  exact upperFolnerDensity_mono Φ hsub

/-- Monotonicity of uniform density on any countable additive abelian group. -/
theorem mono [Countable G] {E₁ E₂ : Set G} (hsub : E₁ ⊆ E₂) {δ₁ δ₂ : ℝ}
    (h₁ : HasUniformDensity E₁ δ₁) (h₂ : HasUniformDensity E₂ δ₂) : δ₁ ≤ δ₂ :=
  mono_of_existsFolnerSeq (exists_isFolnerSeq_of_countable G) hsub h₁ h₂

/-- Complement rule for uniform density under `δ ≤ 1`. -/
theorem compl_of_le_one {E : Set G} {δ : ℝ} (hδ1 : δ ≤ 1) (hE : HasUniformDensity E δ) :
    HasUniformDensity Eᶜ (1 - δ) := by
  classical
  rw [hasUniformDensity_def]; refine ⟨sub_nonneg.mpr hδ1, fun Φ hΦ ↦ ?_⟩
  have heq : (fun N ↦ (((Φ N).filter (· ∈ Eᶜ)).card : ℝ) / ((Φ N).card : ℝ)) =
      fun N ↦ 1 - (((Φ N).filter (· ∈ E)).card : ℝ) / ((Φ N).card : ℝ) := by
    ext N; have hpos : (0 : ℝ) < ((Φ N).card : ℝ) := Nat.cast_pos.mpr (hΦ.card_pos N)
    have hsumR : (((Φ N).filter (· ∈ E)).card : ℝ) +
        (((Φ N).filter (· ∈ Eᶜ)).card : ℝ) = ((Φ N).card : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := Φ N) (p := (· ∈ E))
    rw [eq_sub_iff_add_eq, add_comm, ← add_div, hsumR, div_self hpos.ne']
  rw [heq]; exact (tendsto_const_nhds (x := (1 : ℝ))).sub (hE.tendsto hΦ)

/-- Complement rule for uniform density on any countable additive abelian group. -/
theorem compl [Countable G] {E : Set G} {δ : ℝ} (hE : HasUniformDensity E δ) :
    HasUniformDensity Eᶜ (1 - δ) := compl_of_le_one hE.le_one hE

/-- Translation invariance of `Dynamics.HasUniformDensity`. -/
theorem vadd {E : Set G} {δ : ℝ} (hE : HasUniformDensity E δ) (g : G) :
    HasUniformDensity (g +ᵥ E) δ := by
  classical
  refine ⟨hE.nonneg, fun Φ hΦ ↦ ?_⟩
  have hdiff : Tendsto (fun N ↦ |(((g +ᵥ E) ∩ (Φ N : Set G)).ncard : ℝ) / ((Φ N).card : ℝ) -
      ((E ∩ (Φ N : Set G)).ncard : ℝ) / ((Φ N).card : ℝ)|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun N ↦ abs_ncardRatio_vadd_sub_le (hΦ.nonempty N) g E) (hΦ.tendsto_symmDiff_sub g)
  simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hdiff).add (hE.2 Φ hΦ)

/-- Difference-shift invariance of `Dynamics.HasUniformDensity`. -/
theorem sub_singleton {E : Set G} {δ : ℝ} (hE : HasUniformDensity E δ) (g : G) :
    HasUniformDensity (E - {g}) δ := by rw [sub_singleton_eq_neg_vadd]; exact hE.vadd (-g)

/-- Downward monotonicity of uniform density `0`. -/
theorem eq_zero_of_subset {E₁ E₂ : Set G} (hsub : E₁ ⊆ E₂)
    (hE₂ : HasUniformDensity E₂ 0) : HasUniformDensity E₁ 0 :=
  ⟨le_rfl, fun Φ hΦ ↦ squeeze_zero (fun N ↦ ncard_ratio_nonneg (Φ N) E₁) (fun N ↦ by
    have hle := Set.ncard_le_ncard (Set.inter_subset_inter_left (Φ N : Set G) hsub)
      ((Φ N).finite_toSet.subset Set.inter_subset_right)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _)) (hE₂.2 Φ hΦ)⟩

/-- Upward monotonicity of uniform density `1`. -/
theorem eq_one_of_subset {E₁ E₂ : Set G} (hsub : E₁ ⊆ E₂)
    (hE₁ : HasUniformDensity E₁ 1) : HasUniformDensity E₂ 1 :=
  ⟨zero_le_one, fun Φ hΦ ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le (hE₁.2 Φ hΦ)
    tendsto_const_nhds (fun N ↦ by
      have hle := Set.ncard_le_ncard (Set.inter_subset_inter_left (Φ N : Set G) hsub)
        ((Φ N).finite_toSet.subset Set.inter_subset_right)
      exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _))
    (fun N ↦ ncard_ratio_le_one (Φ N) E₂)⟩

/-- Intersecting with a set of uniform density `1` preserves uniform density. -/
theorem inter_of_eq_one_left {E₁ E₂ : Set G} {δ : ℝ} (h₁ : HasUniformDensity E₁ 1)
    (h₂ : HasUniformDensity E₂ δ) : HasUniformDensity (E₁ ∩ E₂) δ := by
  have h₁c : HasUniformDensity E₁ᶜ 0 := by simpa using h₁.compl_of_le_one le_rfl
  refine ⟨h₂.nonneg, fun Φ hΦ ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (h₂.2 Φ hΦ).sub (h₁c.2 Φ hΦ)) (h₂.2 Φ hΦ) (fun N ↦ ?_) (fun N ↦ ?_)⟩
  · rw [sub_le_iff_le_add, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hsub : E₂ ∩ (Φ N : Set G) ⊆ ((E₁ ∩ E₂) ∩ (Φ N : Set G)) ∪ (E₁ᶜ ∩ (Φ N : Set G)) := by
      rintro x ⟨hx₂, hxS⟩; by_cases hx₁ : x ∈ E₁
      · exact Set.mem_union_left _ ⟨⟨hx₁, hx₂⟩, hxS⟩
      · exact Set.mem_union_right _ ⟨hx₁, hxS⟩
    have hfin : (((E₁ ∩ E₂) ∩ (Φ N : Set G)) ∪ (E₁ᶜ ∩ (Φ N : Set G))).Finite :=
      ((Φ N).finite_toSet.subset Set.inter_subset_right).union
        ((Φ N).finite_toSet.subset Set.inter_subset_right)
    exact_mod_cast (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_union_le _ _)
  · have hle := Set.ncard_le_ncard
      (Set.inter_subset_inter_left (Φ N : Set G) (Set.inter_subset_right (s := E₁) (t := E₂)))
      ((Φ N).finite_toSet.subset Set.inter_subset_right)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _)

/-- Symmetric right-hand form of `inter_of_eq_one_left`. -/
theorem inter_of_eq_one_right {E₁ E₂ : Set G} {δ : ℝ} (h₁ : HasUniformDensity E₁ δ)
    (h₂ : HasUniformDensity E₂ 1) : HasUniformDensity (E₁ ∩ E₂) δ := by
  rw [inter_comm]; exact inter_of_eq_one_left h₂ h₁

/-- Unioning with a set of uniform density `0` preserves uniform density. -/
theorem union_of_eq_zero_left {E₁ E₂ : Set G} {δ : ℝ} (h₁ : HasUniformDensity E₁ 0)
    (h₂ : HasUniformDensity E₂ δ) : HasUniformDensity (E₁ ∪ E₂) δ :=
  ⟨h₂.nonneg, fun Φ hΦ ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le (h₂.2 Φ hΦ)
    (by simpa using (h₁.2 Φ hΦ).add (h₂.2 Φ hΦ)) (fun N ↦ by
      have hle := Set.ncard_le_ncard
        (Set.inter_subset_inter_left (Φ N : Set G) (Set.subset_union_right (s := E₁) (t := E₂)))
        ((Φ N).finite_toSet.subset Set.inter_subset_right)
      exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _)) (fun N ↦ by
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [Set.union_inter_distrib_right]; exact_mod_cast Set.ncard_union_le _ _)⟩

/-- Symmetric right-hand form of `union_of_eq_zero_left`. -/
theorem union_of_eq_zero_right {E₁ E₂ : Set G} {δ : ℝ} (h₁ : HasUniformDensity E₁ δ)
    (h₂ : HasUniformDensity E₂ 0) : HasUniformDensity (E₁ ∪ E₂) δ := by
  rw [union_comm]; exact union_of_eq_zero_left h₂ h₁

/-- Subtracting a set of uniform density `0` preserves uniform density. -/
theorem sdiff_of_eq_zero {E₁ E₂ : Set G} {δ : ℝ} (h₁ : HasUniformDensity E₁ δ)
    (h₂ : HasUniformDensity E₂ 0) : HasUniformDensity (E₁ \ E₂) δ := by
  rw [Set.sdiff_eq]; exact inter_of_eq_one_right h₁ (by simpa using h₂.compl_of_le_one zero_le_one)

end HasUniformDensity

/-- The empty set has uniform density `0`. -/
theorem hasUniformDensity_empty : HasUniformDensity (∅ : Set G) 0 := ⟨le_rfl, fun _ _ ↦ by simp⟩

/-- The full group has uniform density `1`. -/
theorem hasUniformDensity_univ : HasUniformDensity (Set.univ : Set G) 1 := by
  refine ⟨zero_le_one, fun Φ hΦ ↦ tendsto_const_nhds.congr' (Eventually.of_forall fun N ↦ ?_)⟩
  dsimp only
  rw [Set.univ_inter, Set.ncard_coe_finset, div_self (Nat.cast_pos.mpr (hΦ.card_pos N)).ne']

/-- Translation equivalence for `Dynamics.HasUniformDensity`. -/
theorem hasUniformDensity_vadd_iff (E : Set G) (g : G) (δ : ℝ) :
    HasUniformDensity (g +ᵥ E) δ ↔ HasUniformDensity E δ :=
  ⟨fun h ↦ by simpa using h.vadd (-g), fun h ↦ h.vadd g⟩

/-- Difference-shift equivalence for `Dynamics.HasUniformDensity`. -/
theorem hasUniformDensity_sub_singleton_iff (E : Set G) (g : G) (δ : ℝ) :
    HasUniformDensity (E - {g}) δ ↔ HasUniformDensity E δ := by
  rw [sub_singleton_eq_neg_vadd]; exact hasUniformDensity_vadd_iff E (-g) δ

/-- A finite intersection of sets of uniform density `1` has uniform density `1`. -/
theorem HasUniformDensity.biInter_eq_one {ι : Type*} (F : Finset ι) (E : ι → Set G)
    (hE : ∀ i ∈ F, HasUniformDensity (E i) 1) : HasUniformDensity (⋂ i ∈ F, E i) 1 := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using hasUniformDensity_univ
  | insert i s his ih =>
    simpa [Finset.set_biInter_insert] using
      (hE i (Finset.mem_insert_self i s)).inter_of_eq_one_left
        (ih fun j hj ↦ hE j (Finset.mem_insert_of_mem hj))

/-- A finite intersection of translates of a set of uniform density `1` has uniform density `1`. -/
theorem HasUniformDensity.iInter_vadd_eq_one {E : Set G} (hE : HasUniformDensity E 1)
    (F : Finset G) : HasUniformDensity (⋂ a ∈ F, a +ᵥ E) 1 :=
  HasUniformDensity.biInter_eq_one (E := fun a ↦ a +ᵥ E) F fun a _ ↦ hE.vadd a

/-- A finite intersection of difference shifts of a set of uniform density `1` has uniform density
`1`. -/
theorem HasUniformDensity.iInter_sub_singleton_eq_one {E : Set G} (hE : HasUniformDensity E 1)
    (F : Finset G) : HasUniformDensity (⋂ a ∈ F, (E - {a})) 1 := by
  rw [show (⋂ a ∈ F, (E - {a})) = ⋂ a ∈ F, ((-a) +ᵥ E) from
    Set.iInter₂_congr fun a _ ↦ sub_singleton_eq_neg_vadd E a]
  exact HasUniformDensity.biInter_eq_one (E := fun a ↦ (-a) +ᵥ E) F fun a _ ↦ hE.vadd (-a)

/-- A finite union of sets of uniform density `0` has uniform density `0`. -/
theorem HasUniformDensity.biUnion_eq_zero {ι : Type*} (F : Finset ι) (E : ι → Set G)
    (hE : ∀ i ∈ F, HasUniformDensity (E i) 0) : HasUniformDensity (⋃ i ∈ F, E i) 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using hasUniformDensity_empty
  | insert i s his ih =>
    simpa [Finset.set_biUnion_insert] using
      (hE i (Finset.mem_insert_self i s)).union_of_eq_zero_left
        (ih fun j hj ↦ hE j (Finset.mem_insert_of_mem hj))

/-- Pigeonhole lower bound for finite intersections of uniform-density sets along any Følner
sequence: $1 - \sum_{i \in F} (1 - \delta_i) \le \overline{d}_{(\Phi_N)}(\bigcap_{i \in F} E_i)$. -/
theorem HasUniformDensity.upperFolnerDensity_biInter_ge {ι : Type*} (F : Finset ι)
    (E : ι → Set G) (δ : ι → ℝ) (hE : ∀ i ∈ F, HasUniformDensity (E i) (δ i))
    {Φ : ℕ → Finset G} (hΦ : IsFolnerSeq Φ) :
    1 - ∑ i ∈ F, (1 - δ i) ≤ upperFolnerDensity Φ (⋂ i ∈ F, E i) := by
  classical
  let r (A : Set G) (N : ℕ) : ℝ := ((A ∩ (Φ N : Set G)).ncard : ℝ) / ((Φ N).card : ℝ)
  have hpair : ∀ (A B : Set G) (N : ℕ), r A N + r B N - 1 ≤ r (A ∩ B) N := fun A B N ↦ by
    have hpos : (0 : ℝ) < ((Φ N).card : ℝ) := Nat.cast_pos.mpr (hΦ.card_pos N)
    have hfinA : (A ∩ (Φ N : Set G)).Finite := (Φ N).finite_toSet.subset Set.inter_subset_right
    have hfinB : (B ∩ (Φ N : Set G)).Finite := (Φ N).finite_toSet.subset Set.inter_subset_right
    have hun : ((A ∩ (Φ N : Set G)) ∪ (B ∩ (Φ N : Set G))).ncard ≤ (Φ N).card :=
      (Set.ncard_le_ncard (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
        (Φ N).finite_toSet).trans_eq (Set.ncard_coe_finset _)
    have hadd := Set.ncard_union_add_ncard_inter _ _ hfinA hfinB
    have hinter : (A ∩ (Φ N : Set G)) ∩ (B ∩ (Φ N : Set G)) = (A ∩ B) ∩ (Φ N : Set G) := by
      ext x; simp only [Set.mem_inter_iff]; exact ⟨fun ⟨⟨a, s⟩, ⟨b, _⟩⟩ ↦ ⟨⟨a, b⟩, s⟩,
        fun ⟨⟨a, b⟩, s⟩ ↦ ⟨⟨a, s⟩, ⟨b, s⟩⟩⟩
    rw [hinter] at hadd
    have hnat : (A ∩ (Φ N : Set G)).ncard + (B ∩ (Φ N : Set G)).ncard ≤
        ((A ∩ B) ∩ (Φ N : Set G)).ncard + (Φ N).card := by omega
    have hR : ((A ∩ (Φ N : Set G)).ncard : ℝ) + ((B ∩ (Φ N : Set G)).ncard : ℝ) ≤
        (((A ∩ B) ∩ (Φ N : Set G)).ncard : ℝ) + ((Φ N).card : ℝ) := by exact_mod_cast hnat
    dsimp [r]; rw [sub_le_iff_le_add, ← div_self hpos.ne', ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hR hpos.le
  have hbound : ∀ (s : Finset ι) (N : ℕ), 1 - ∑ i ∈ s, (1 - r (E i) N) ≤ r (⋂ i ∈ s, E i) N := by
    intro s N; induction s using Finset.induction_on with
    | empty =>
      have hemp : (⋂ i ∈ (∅ : Finset ι), E i) = Set.univ := by simp
      rw [Finset.sum_empty, sub_zero, hemp]; dsimp [r]
      rw [Set.univ_inter, Set.ncard_coe_finset, div_self (Nat.cast_pos.mpr (hΦ.card_pos N)).ne']
    | insert i s his ih =>
      simp only [Finset.sum_insert his, Finset.set_biInter_insert]
      linarith [hpair (E i) (⋂ j ∈ s, E j) N]
  have hsum_lim : Tendsto (fun N : ℕ ↦ ∑ i ∈ F, (1 - r (E i) N)) atTop
      (𝓝 (∑ i ∈ F, (1 - δ i))) := by
    clear hbound
    induction F using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      simp only [Finset.sum_insert his]
      exact (tendsto_const_nhds.sub ((hE i (Finset.mem_insert_self i s)).2 Φ hΦ)).add
        (ih fun j hj ↦ hE j (Finset.mem_insert_of_mem hj))
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hsum_lim
  rw [upperFolnerDensity_eq_ncard, ← hlim.limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall (hbound F)) hlim.isCoboundedUnder_le
    (isBoundedUnder_ncardRatio Φ (⋂ i ∈ F, E i))

/-- The **uniform density** $d_U(E)$ of $E \subseteq G$: the infimum of all $\delta \ge 0$
witnessing `HasUniformDensity E δ` (returning `0` when empty). -/
noncomputable def uniformDensity (E : Set G) : ℝ := sInf {δ : ℝ | HasUniformDensity E δ}

/-- Definitional formula for `Dynamics.uniformDensity`. -/
theorem uniformDensity_def (E : Set G) :
    uniformDensity E = sInf {δ : ℝ | HasUniformDensity E δ} := rfl

/-- Uniform density is always nonnegative. -/
theorem uniformDensity_nonneg (E : Set G) : 0 ≤ uniformDensity E :=
  Real.sInf_nonneg fun _ h ↦ h.nonneg

/-- Whenever `G` admits a Følner sequence, `uniformDensity E` equals any uniform density
witness `δ`. -/
theorem uniformDensity_eq_of_existsFolnerSeq (hG : ∃ Φ : ℕ → Finset G, IsFolnerSeq Φ)
    {E : Set G} {δ : ℝ} (hE : HasUniformDensity E δ) : uniformDensity E = δ := by
  have hset : {δ' : ℝ | HasUniformDensity E δ'} = {δ} := by
    ext δ'; exact ⟨fun h ↦ HasUniformDensity.unique_of_existsFolnerSeq hG h hE, fun h ↦ h ▸ hE⟩
  rw [uniformDensity_def, hset, csInf_singleton]

/-- On any countable additive abelian group, if `HasUniformDensity E δ`, then
`uniformDensity E = δ`. -/
theorem uniformDensity_eq_of_hasUniformDensity [Countable G] {E : Set G} {δ : ℝ}
    (hE : HasUniformDensity E δ) : uniformDensity E = δ :=
  uniformDensity_eq_of_existsFolnerSeq (exists_isFolnerSeq_of_countable G) hE

/-- On any countable additive abelian group, `uniformDensity E ≤ 1`. -/
theorem uniformDensity_le_one [Countable G] (E : Set G) : uniformDensity E ≤ 1 := by
  by_cases h : ∃ δ : ℝ, HasUniformDensity E δ
  · obtain ⟨δ, hδ⟩ := h; rw [uniformDensity_eq_of_hasUniformDensity hδ]; exact hδ.le_one
  · have hemp : {δ : ℝ | HasUniformDensity E δ} = ∅ := by ext δ; simpa using fun hδ ↦ h ⟨δ, hδ⟩
    rw [uniformDensity_def, hemp, Real.sInf_empty]; exact zero_le_one

/-- The empty set has uniform density `0`. -/
@[simp, grind =]
theorem uniformDensity_empty [Countable G] : uniformDensity (∅ : Set G) = 0 :=
  uniformDensity_eq_of_hasUniformDensity hasUniformDensity_empty

/-- The full group has uniform density `1` whenever `G` is countable. -/
@[simp, grind =]
theorem uniformDensity_univ [Countable G] : uniformDensity (Set.univ : Set G) = 1 :=
  uniformDensity_eq_of_hasUniformDensity hasUniformDensity_univ

/-- Unconditional translation invariance of `Dynamics.uniformDensity`. -/
@[simp]
theorem uniformDensity_vadd (E : Set G) (g : G) :
    uniformDensity (g +ᵥ E) = uniformDensity E := by
  rw [uniformDensity_def, uniformDensity_def]; congr 1; ext δ
  exact hasUniformDensity_vadd_iff E g δ

/-- Unconditional difference-shift invariance of `Dynamics.uniformDensity`. -/
theorem uniformDensity_sub_singleton (E : Set G) (g : G) :
    uniformDensity (E - {g}) = uniformDensity E := by
  rw [uniformDensity_def, uniformDensity_def]
  congr 1; ext δ; exact hasUniformDensity_sub_singleton_iff E g δ

/-- Monotonicity of `uniformDensity` for sets possessing uniform density on a countable abelian
group. -/
theorem uniformDensity_mono [Countable G] {E₁ E₂ : Set G} (hsub : E₁ ⊆ E₂)
    (h₁ : ∃ δ₁, HasUniformDensity E₁ δ₁) (h₂ : ∃ δ₂, HasUniformDensity E₂ δ₂) :
    uniformDensity E₁ ≤ uniformDensity E₂ := by
  obtain ⟨δ₁, hδ₁⟩ := h₁; obtain ⟨δ₂, hδ₂⟩ := h₂
  rw [uniformDensity_eq_of_hasUniformDensity hδ₁, uniformDensity_eq_of_hasUniformDensity hδ₂]
  exact HasUniformDensity.mono hsub hδ₁ hδ₂

end UniformDensity

end Dynamics
