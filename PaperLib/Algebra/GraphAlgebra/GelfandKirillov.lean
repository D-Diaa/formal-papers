module

public import PaperLib.Algebra.GraphAlgebra.AcyclicMatrix
public import PaperLib.Algebra.GraphAlgebra.DisjointCycles
public import PaperLib.Algebra.GraphAlgebra.NormalFormFiltration

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Combinatorics.Quiver.BoundedPaths
import TauCeti.RepresentationTheory.Quiver.FirstArrow

/-!
# Gelfand–Kirillov Dimension of Leavitt Path Algebras

This module proves the Alahmadi–Alsuhami–Jain–Zelmanov theorem determining the Gelfand–Kirillov
dimension `Algebra.gkDim k (Quiver.LeavittPathAlgebra k V)` of the Leavitt path algebra of any
finite quiver `V` over any field `k`, unconditionally under standard Lean axioms:

1. **Exponential growth**: `gkDim_eq_top_of_not_hasDisjointCycles` when cycles are not disjoint.
2. **Disjoint-cycles path counting & polynomial bounds**: `gkDim_le_of_hasDisjointCycles`,
   `two_mul_maxCycleChainLength_sub_one_le_gkDim`, and `two_mul_maxExitCycleChainLength_le_gkDim`.
3. **Main AAJZ theorems & `ℚ`-witnesses**: `gkDim_eq_of_hasDisjointCycles`,
   `gkDim_eq_ite_of_hasDisjointCycles`, `gkDim_lt_top_iff_hasDisjointCycles`,
   `gkDim_rat_orientedA2`, `gkDim_rat_disjointTwoLoopsQuiver`, and `gkDim_rat_completeTwoQuiver`.

## Main declarations

* `Quiver.LeavittPathAlgebra.gkDim_eq_top_of_not_hasDisjointCycles`,
  `Quiver.LeavittPathAlgebra.gkDim_le_of_hasDisjointCycles`,
  `Quiver.LeavittPathAlgebra.two_mul_maxCycleChainLength_sub_one_le_gkDim`,
  `Quiver.LeavittPathAlgebra.two_mul_maxExitCycleChainLength_le_gkDim`.
* `Quiver.LeavittPathAlgebra.gkDim_eq_of_hasDisjointCycles`,
  `Quiver.LeavittPathAlgebra.gkDim_eq_ite_of_hasDisjointCycles`,
  `Quiver.LeavittPathAlgebra.gkDim_lt_top_iff_hasDisjointCycles`.
* `Quiver.LeavittPathAlgebra.gkDim_rat_orientedA2`,
  `Quiver.LeavittPathAlgebra.gkDim_rat_disjointTwoLoopsQuiver`,
  `Quiver.LeavittPathAlgebra.gkDim_rat_completeTwoQuiver`.
-/

public section

universe u v w

namespace Quiver.LeavittPathAlgebra

/-! ### 1. Exponential growth when cycles are not disjoint -/
section ExponentialGrowth
variable {V : Type u} [Quiver.{v} V]
private lemma start_mem_dropLast {a b : V} {p : Path a b} (hp : 0 < p.length) :
    a ∈ p.vertices.dropLast := by
  have h0 : 0 < p.vertices.dropLast.length := by
    rw [List.length_dropLast, Path.vertices_length]; omega
  have hm := List.getElem_mem h0; rwa [List.getElem_dropLast, Path.getElem_vertices_zero] at hm

private lemma comp_right_nil_of_isCycle {v : V} {p q : Path v v}
    (hp : 0 < p.length) (hpq : (p.comp q).IsCycle) : q = Path.nil := by
  have hnd := hpq.2
  rw [Path.vertices_comp, List.dropLast_append_of_ne_nil q.vertices_ne_nil,
    List.nodup_append] at hnd
  refine (Path.length_eq_zero_iff q).mp ?_; by_contra hqpos
  exact hnd.2.2 v (start_mem_dropLast hp) v (start_mem_dropLast (Nat.pos_of_ne_zero hqpos)) rfl

private def wordPath {v : V} (c₁ c₂ : Path v v) : List Bool → Path v v
  | [] => Path.nil | b :: bs => (if b then c₁ else c₂).comp (wordPath c₁ c₂ bs)

private lemma wordPath_length_le {v : V} (c₁ c₂ : Path v v) (w : List Bool) :
    (wordPath c₁ c₂ w).length ≤ w.length * max c₁.length c₂.length := by
  induction w with | nil => simp [wordPath] | cons b bs ih =>
    simp only [wordPath, Path.length_comp, List.length_cons, Nat.add_mul, one_mul]
    have : (if b then c₁ else c₂).length ≤ max c₁.length c₂.length := by cases b <;> simp
    omega

private lemma wordPath_injective {v : V} {c₁ c₂ : Path v v} (h₁ : c₁.IsCycle) (h₂ : c₂.IsCycle)
    (hne : c₁ ≠ c₂) : Function.Injective (wordPath c₁ c₂) := by
  have hhead : ∀ {a₁ a₂ p₁ p₂ : Path v v}, a₁.IsCycle → a₂.IsCycle →
      a₁.comp p₁ = a₂.comp p₂ → a₁ = a₂ := fun {a₁ a₂ _ _} ha₁ ha₂ hcomp ↦ by
    rcases le_total a₁.length a₂.length with hle | hle
    · obtain ⟨r, ⟨hr, _⟩, _⟩ := Path.levi hcomp hle
      simpa [comp_right_nil_of_isCycle ha₁.length_pos (hr ▸ ha₂)] using hr.symm
    · obtain ⟨r, ⟨hr, _⟩, _⟩ := Path.levi hcomp.symm hle
      simpa [comp_right_nil_of_isCycle ha₂.length_pos (hr ▸ ha₁)] using hr
  have hpos : ∀ b : Bool, 0 < (if b then c₁ else c₂).length := fun b ↦ by
    cases b <;> [exact h₂.length_pos; exact h₁.length_pos]
  intro w₁; induction w₁ with
  | nil => intro w₂ h; cases w₂ with | nil => rfl | cons b₂ _ =>
      have hl := congrArg Path.length h; simp only [wordPath, Path.length_nil, Path.length_comp]
        at hl; have := hpos b₂; omega
  | cons b₁ _ ih => intro w₂ h; cases w₂ with
    | nil =>
      have hl := congrArg Path.length h; simp only [wordPath, Path.length_nil, Path.length_comp]
        at hl; have := hpos b₁; omega
    | cons b₂ _ =>
      simp only [wordPath] at h
      have heq := hhead (by cases b₁ <;> assumption) (by cases b₂ <;> assumption) h
      obtain rfl : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
      exact congrArg (b₁ :: ·) (ih (Path.comp_injective_right _ h))

private lemma subspacePowGrowth_eq_top_of_exp {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (W : Submodule k A) (hW : Module.Finite k W) (h1 : (1 : A) ∈ W)
    {L : ℕ} (hL : 1 ≤ L) (hexp : ∀ m : ℕ, 1 ≤ m → 2 ^ m ≤ Module.finrank k ↑(W ^ (L * m))) :
    Algebra.subspacePowGrowth k W = ⊤ := by
  rw [eq_top_iff]; refine le_of_forall_lt fun x hx ↦ ?_
  obtain ⟨M, hxM, _⟩ := EReal.lt_iff_exists_real_btwn.mp hx
  refine hxM.trans_le ?_; rw [Algebra.subspacePowGrowth_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M' : ℝ := max M 0; let R : ℝ := 4 * (L : ℝ) * M' / Real.log 2 + 1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (R ^ 2)
  refine Filter.le_limsup_of_frequently_le ((Filter.eventually_ge_atTop (max (max 2 L) N₀)).mono
    fun n hn ↦ ?_).frequently (by isBoundedDefault)
  refine EReal.coe_le_coe ?_
  have hn2 : 2 ≤ n := (le_max_left 2 L).trans ((le_max_left _ N₀).trans hn)
  have hnL : L ≤ n := (le_max_right 2 L).trans ((le_max_left _ N₀).trans hn)
  have hnN₀ : N₀ ≤ n := (le_max_right _ N₀).trans hn
  have _ : Module.Finite k ↑(W ^ n) := Algebra.finite_pow hW n
  have hfr : (2 ^ (n / L) : ℕ) ≤ Module.finrank k ↑(W ^ n) :=
    (hexp (n / L) (Nat.div_pos hnL (by omega))).trans (Submodule.finrank_mono
      (pow_le_pow_right' (Submodule.one_le.mpr h1) (Nat.mul_div_le n L)))
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlogn_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hsq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
    calc Real.log (n : ℝ) = Real.log (Real.sqrt (n : ℝ) ^ 2) := by rw [Real.sq_sqrt hn_pos.le]
      _ = 2 * Real.log (Real.sqrt (n : ℝ)) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * Real.sqrt (n : ℝ) := by linarith
  have hlog_fr : ((n / L : ℕ) : ℝ) * Real.log 2 ≤ Real.log (Module.finrank k ↑(W ^ n)) := by
    rw [← Real.log_pow]; exact_mod_cast Real.log_le_log (by positivity) (Nat.cast_le.mpr hfr)
  have hnm : (n : ℝ) ≤ 2 * (L : ℝ) * ((n / L : ℕ) : ℝ) := by
    have hlt := Nat.lt_mul_div_succ n (by omega : 0 < L); have hdm := Nat.div_pos hnL (by omega)
    exact_mod_cast (show n ≤ 2 * L * (n / L) by
      have := Nat.mul_le_mul_left L (show n / L + 1 ≤ 2 * (n / L) by omega); linarith)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_ge : R ≤ Real.sqrt (n : ℝ) :=
    (Real.le_sqrt (by positivity) hn_pos.le).mpr (hN₀.le.trans (Nat.cast_le.mpr hnN₀))
  have hM'_le : M' ≤ Real.sqrt (n : ℝ) * Real.log 2 / (4 * (L : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have := (div_le_iff₀ hlog2).mp (show 4 * (L : ℝ) * M' / Real.log 2 ≤ Real.sqrt (n : ℝ) by
      linarith); linarith
  have hstep1 : Real.sqrt (n : ℝ) * Real.log 2 / (4 * (L : ℝ)) ≤
      (n : ℝ) * Real.log 2 / (2 * (L : ℝ) * Real.log (n : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc Real.sqrt (n : ℝ) * Real.log 2 * (2 * (L : ℝ) * Real.log (n : ℝ))
        ≤ Real.sqrt (n : ℝ) * Real.log 2 * (2 * (L : ℝ) * (2 * Real.sqrt (n : ℝ))) := by gcongr
      _ = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * Real.log 2 * (4 * (L : ℝ)) := by ring
      _ = (n : ℝ) * Real.log 2 * (4 * (L : ℝ)) := by rw [Real.mul_self_sqrt hn_pos.le]
  have hstep2 : (n : ℝ) * Real.log 2 / (2 * (L : ℝ) * Real.log (n : ℝ)) ≤
      Real.log (Module.finrank k ↑(W ^ n)) / Real.log (n : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hlogn_pos]
    calc (n : ℝ) * Real.log 2 * Real.log (n : ℝ)
        ≤ (2 * (L : ℝ) * ((n / L : ℕ) : ℝ)) * Real.log 2 * Real.log (n : ℝ) := by gcongr
      _ = (2 * (L : ℝ) * Real.log (n : ℝ)) * (((n / L : ℕ) : ℝ) * Real.log 2) := by ring
      _ ≤ (2 * (L : ℝ) * Real.log (n : ℝ)) * Real.log (Module.finrank k ↑(W ^ n)) := by gcongr
      _ = Real.log (Module.finrank k ↑(W ^ n)) * (2 * (L : ℝ) * Real.log (n : ℝ)) := by ring
  exact ((le_max_left M 0).trans hM'_le).trans (hstep1.trans hstep2)

/-- **Exponential growth when cycles are not disjoint**: if `V` is a finite quiver failing
`HasDisjointCycles V` and `k` is a field, then `Algebra.gkDim k (LeavittPathAlgebra k V) = ⊤`. -/
theorem gkDim_eq_top_of_not_hasDisjointCycles (k : Type w) [Field k] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] (h : ¬ HasDisjointCycles V) :
    Algebra.gkDim k (LeavittPathAlgebra k V) = ⊤ := by
  rw [hasDisjointCycles_iff] at h; push Not at h; obtain ⟨v, c₁, c₂, hc₁, hc₂, hne⟩ := h
  let L : ℕ := max c₁.length c₂.length; have hL : 1 ≤ L := le_trans hc₁.length_pos (le_max_left _ _)
  let W := generatorSubspace k V; have hW_fin : Module.Finite k W := finite_generatorSubspace k
  have h1W : (1 : LeavittPathAlgebra k V) ∈ W := one_mem_generatorSubspace k
  have hgrowth : Algebra.subspacePowGrowth k W = ⊤ :=
    subspacePowGrowth_eq_top_of_exp W hW_fin h1W hL fun m hm ↦ by
      let P : (Fin m → Bool) → Path v v := fun f ↦ wordPath c₁ c₂ (List.ofFn f)
      let spec := defaultSpecialEdge (unitWeight V)
      have hli := linearIndependent_monomials (k := k) spec P (fun _ ↦ Path.nil)
        (fun _ _ hf ↦ List.ofFn_injective ((wordPath_injective hc₁ hc₂ hne) (congrArg Prod.fst hf)))
        (fun _ ↦ isNodPath_monomial_nil spec _)
      have hmem : ∀ f : Fin m → Bool, normalFormMonomial k (P f) Path.nil ∈ W ^ (L * m) := fun f ↦
        normalFormMonomial_mem_gen_pow k (P f) Path.nil <| by
          have hlen := wordPath_length_le c₁ c₂ (List.ofFn f); simp only [List.length_ofFn] at hlen
          rw [Path.length_nil, add_zero, mul_comm L m]; exact max_le (Nat.mul_pos hm hL) hlen
      have _ : Module.Finite k ↑(W ^ (L * m)) := Algebra.finite_pow hW_fin (L * m)
      simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
        (hli.codRestrict (W ^ (L * m)) hmem).fintype_card_le_finrank
  exact eq_top_iff.mpr (hgrowth ▸ Algebra.subspacePowGrowth_le_gkDim hW_fin h1W)
end ExponentialGrowth

/-! ### 2. Disjoint-cycles path counting and polynomial upper bound -/

section PolynomialUpperBound
variable {V : Type u} [Quiver.{v} V]

private lemma firstArrow_pos {a b : V} (p : Path a b) (hp : 0 < p.length) :
    ∃ (x : V) (e : a ⟶ x) (q : Path x b), e.toPath.comp q = p := by
  cases hsplit : TauCeti.pathFirstArrowEquiv a b p with
  | inl h =>
    obtain ⟨rfl⟩ := h
    have hnil : p = Path.nil := by
      simpa [hsplit] using ((TauCeti.pathFirstArrowEquiv a a).left_inv p).symm
    subst hnil; simp at hp
  | inr s =>
    obtain ⟨x, e, q⟩ := s
    exact ⟨x, e, q, by simpa [hsplit] using (TauCeti.pathFirstArrowEquiv a b).left_inv p⟩

private lemma eq_star_of_mem_cycleClass (hdisj : HasDisjointCycles V) {C : CycleClass V}
    {x y₁ y₂ : V} (hx : x ∈ C.vertices) (hy₁ : y₁ ∈ C.vertices) (hy₂ : y₂ ∈ C.vertices)
    (e₁ : x ⟶ y₁) (e₂ : x ⟶ y₂) : (⟨y₁, e₁⟩ : Star x) = ⟨y₂, e₂⟩ := by
  obtain ⟨c, hc, rfl⟩ := CycleClass.exists_rep_at hx
  obtain ⟨z, e₀, q₀, hc_eq⟩ := firstArrow_pos c hc.length_pos
  have huniq : ∀ {y : V} (e : x ⟶ y), y ∈ (CycleClass.mk c hc).vertices →
      (⟨y, e⟩ : Star x) = ⟨z, e₀⟩ := fun {y} e hy ↦ by
    by_cases hyx : y = x
    · subst hyx
      exact Path.star_mk_eq_of_toPath_comp_eq (p₁ := Path.nil) (p₂ := q₀)
        (by simpa using (hdisj y e.toPath c (Path.isCycle_toPath e) hc).trans hc_eq.symm)
    · obtain ⟨p₁, p₂, hp_comp⟩ := c.exists_eq_comp_of_mem_vertices hy
      have hp₁_pos : 0 < p₁.length :=
        Nat.pos_of_ne_zero fun h0 ↦ hyx (Path.eq_of_length_zero p₁ h0).symm
      have hc_nd := hc.2
      rw [hp_comp, Path.vertices_comp, List.dropLast_append_of_ne_nil p₂.vertices_ne_nil,
        List.nodup_append] at hc_nd
      have hc' : (e.toPath.comp p₂).IsCycle := ⟨by simp, by
        rw [Path.vertices_comp, Path.vertices_toPath, List.dropLast_cons_of_ne_nil (by simp),
          List.dropLast_singleton, List.singleton_append,
          List.dropLast_cons_of_ne_nil p₂.vertices_ne_nil, List.nodup_cons]
        exact ⟨fun hm ↦ hc_nd.2.2 x (start_mem_dropLast hp₁_pos) x hm rfl, hc_nd.2.1⟩⟩
      exact Path.star_mk_eq_of_toPath_comp_eq
        ((hdisj x (e.toPath.comp p₂) c hc' hc).trans hc_eq.symm)
  exact (huniq e₁ hy₁).trans (huniq e₂ hy₂).symm

private lemma path_eq_of_mem_cycleClass_of_length_eq (hdisj : HasDisjointCycles V)
    {C : CycleClass V} : ∀ (k : ℕ) {x y₁ y₂ : V} (p₁ : Path x y₁) (p₂ : Path x y₂),
      p₁.length = k → p₂.length = k →
      (∀ z ∈ p₁.vertices, z ∈ C.vertices) → (∀ z ∈ p₂.vertices, z ∈ C.vertices) →
      y₁ = y₂ ∧ HEq p₁ p₂
  | 0, _, _, _, p₁, p₂, h₁, h₂, _, _ => by
    cases p₁ with
    | nil => cases p₂ with | nil => exact ⟨rfl, .rfl⟩ | cons _ _ => simp at h₂
    | cons _ _ => simp at h₁
  | k + 1, x, _, _, p₁, p₂, h₁, h₂, hp₁, hp₂ => by
    obtain ⟨z₁, e₁, q₁, rfl⟩ := firstArrow_pos p₁ (by omega)
    obtain ⟨z₂, e₂, q₂, rfl⟩ := firstArrow_pos p₂ (by omega)
    have hz₁ : z₁ ∈ C.vertices := hp₁ z₁
      (by rw [Path.vertices_comp, List.mem_append]; exact Or.inr (Path.start_mem_vertices q₁))
    have hz₂ : z₂ ∈ C.vertices := hp₂ z₂
      (by rw [Path.vertices_comp, List.mem_append]; exact Or.inr (Path.start_mem_vertices q₂))
    obtain ⟨rfl, he⟩ := Sigma.mk.inj
      (eq_star_of_mem_cycleClass hdisj (hp₁ x (Path.start_mem_vertices _)) hz₁ hz₂ e₁ e₂)
    obtain rfl := eq_of_heq he; simp only [Path.length_comp, Path.length_toPath] at h₁ h₂
    obtain ⟨rfl, hq⟩ := path_eq_of_mem_cycleClass_of_length_eq hdisj k q₁ q₂ (by omega) (by omega)
      (fun z hz ↦ hp₁ z (by rw [Path.vertices_comp, List.mem_append]; exact Or.inr hz))
      (fun z hz ↦ hp₂ z (by rw [Path.vertices_comp, List.mem_append]; exact Or.inr hz))
    obtain rfl := eq_of_heq hq; exact ⟨rfl, .rfl⟩

private lemma exists_closed_subpath_of_not_nodup {a b : V} (p : Path a b) (h : ¬ p.vertices.Nodup) :
    ∃ (x : V) (p₁ : Path a x) (r : Path x x) (p₂ : Path x b),
      0 < r.length ∧ p = p₁.comp (r.comp p₂) := by
  induction p with
  | nil => simp at h
  | @cons y z p' e ih =>
    rw [Path.vertices_cons, List.nodup_concat] at h; by_cases hz : z ∈ p'.vertices
    · obtain ⟨q₁, q₂, hcomp⟩ := p'.exists_eq_comp_of_mem_vertices hz
      refine ⟨z, q₁, q₂.cons e, Path.nil, by simp, ?_⟩; rw [Path.comp_nil, Path.comp_cons, hcomp]
    · obtain ⟨x, q₁, r, q₂, hpos, hcomp⟩ := ih fun hnd ↦ h ⟨hz, hnd⟩
      exact ⟨x, q₁, r, q₂.cons e, hpos, by rw [hcomp, Path.comp_cons, Path.comp_cons]⟩

private lemma exists_isCycle_subpath_of_closed {x : V} (r : Path x x) (hr : 0 < r.length) :
    ∃ (y : V) (q₁ : Path x y) (c : Path y y) (q₂ : Path y x),
      c.IsCycle ∧ r = q₁.comp (c.comp q₂) := by
  suffices ∀ (n : ℕ) {x : V} (r : Path x x), r.length = n → 0 < n →
      ∃ (y : V) (q₁ : Path x y) (c : Path y y) (q₂ : Path y x),
        c.IsCycle ∧ r = q₁.comp (c.comp q₂) from this r.length r rfl hr
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
    intro x r hlen hpos; by_cases hnd : r.vertices.dropLast.Nodup
    · exact ⟨x, Path.nil, r, Path.nil, ⟨hlen ▸ hpos, hnd⟩, by simp⟩
    · cases r with
      | nil => simp at hlen; omega
      | cons r' e =>
        rw [Path.vertices_cons, List.concat_eq_append, List.dropLast_concat] at hnd
        obtain ⟨_, s₁, t, s₂, ht_pos, hcomp⟩ := exists_closed_subpath_of_not_nodup r' hnd
        have ht_lt : t.length < n := by
          have := congrArg Path.length hcomp
          simp only [Path.length_comp, Path.length_cons] at this hlen; omega
        obtain ⟨y, a₁, c, a₂, hc, ht_eq⟩ := ih t.length ht_lt t rfl ht_pos
        exact ⟨y, s₁.comp a₁, c, (a₂.comp s₂).cons e, hc, by
          rw [hcomp, ht_eq]; simp only [Path.comp_cons, Path.comp_assoc]⟩

private lemma count_vertices_le_comp_left [BEq V] {a b c : V}
    (p : Path a b) (q : Path b c) (x : V) :
    p.vertices.count x ≤ (p.comp q).vertices.count x := by
  have hq : q.vertices = b :: q.vertices.tail := by
    cases h : q.vertices with
    | nil => exact absurd h q.vertices_ne_nil
    | cons _ _ =>
      have h0 := Path.getElem_vertices_zero q; simp only [h, List.getElem_cons_zero] at h0
      simp only [List.tail_cons, h0]
  have hcomp : (p.comp q).vertices = p.vertices ++ q.vertices.tail := by
    rw [Path.vertices_comp]
    conv_lhs => rw [hq, ← List.singleton_append, ← List.append_assoc, Path.dropLast_append_end_eq]
  rw [hcomp, List.count_append]; exact Nat.le_add_right _ _

private lemma count_vertices_le_comp_right [BEq V] {a b c : V}
    (p : Path a b) (q : Path b c) (x : V) :
    q.vertices.count x ≤ (p.comp q).vertices.count x := by
  rw [Path.vertices_comp, List.count_append]; exact Nat.le_add_left _ _

private lemma exists_cycleClass_two_le_count [BEq V] [LawfulBEq V] {a b : V} (p : Path a b)
    (h : ¬ p.vertices.Nodup) :
    ∃ (C : CycleClass V) (y : V), y ∈ C.vertices ∧ 2 ≤ p.vertices.count y := by
  obtain ⟨_, p₁, r, p₂, hr_pos, hp_eq⟩ := exists_closed_subpath_of_not_nodup p h
  obtain ⟨y, q₁, c, q₂, hc, hr_eq⟩ := exists_isCycle_subpath_of_closed r hr_pos
  refine ⟨CycleClass.mk c hc, y, CycleClass.base_mem_vertices c hc, ?_⟩
  have hcomp : p = (p₁.comp q₁).comp (c.comp (q₂.comp p₂)) := by
    rw [hp_eq, hr_eq]; simp only [Path.comp_assoc]
  have h1' : 1 ≤ c.vertices.dropLast.count y :=
    List.count_pos_iff.mpr (start_mem_dropLast hc.length_pos)
  have h2 : 1 ≤ (q₂.comp p₂).vertices.count y := List.count_pos_iff.mpr (Path.start_mem_vertices _)
  have hc2 : 2 ≤ (c.comp (q₂.comp p₂)).vertices.count y := by
    rw [Path.vertices_comp, List.count_append]; omega
  rw [hcomp]; exact hc2.trans (count_vertices_le_comp_right (p₁.comp q₁) _ y)

private lemma exists_first_mem_split {a b : V} (p : Path a b) {S : Set V}
    (h : ∃ x ∈ p.vertices, x ∈ S) :
    ∃ (x : V) (p₁ : Path a x) (p₂ : Path x b),
      p = p₁.comp p₂ ∧ x ∈ S ∧ ∀ z ∈ p₁.vertices.dropLast, z ∉ S := by
  classical
  have hex : ∃ n : ℕ, ∃ (x : V) (p₁ : Path a x) (p₂ : Path x b),
      p = p₁.comp p₂ ∧ x ∈ S ∧ p₁.length = n := by
    obtain ⟨x, hxp, hxS⟩ := h; obtain ⟨p₁, p₂, hcomp⟩ := p.exists_eq_comp_of_mem_vertices hxp
    exact ⟨p₁.length, x, p₁, p₂, hcomp, hxS, rfl⟩
  obtain ⟨x, p₁, p₂, hp_eq, hxS, hmin⟩ := Nat.find_spec hex
  refine ⟨x, p₁, p₂, hp_eq, hxS, fun z hz hzS ↦ ?_⟩
  cases p₁ with
  | nil => simp at hz
  | cons p₁' e =>
    rw [Path.vertices_cons, List.concat_eq_append, List.dropLast_concat] at hz
    obtain ⟨q₁, q₂, hq_comp⟩ := p₁'.exists_eq_comp_of_mem_vertices hz
    have hlt : q₁.length < Nat.find hex := by
      have := congrArg Path.length hq_comp
      simp only [Path.length_comp, Path.length_cons] at this hmin; omega
    exact Nat.find_min hex hlt
      ⟨z, q₁, (q₂.cons e).comp p₂, by rw [hp_eq, hq_comp, ← Path.comp_cons, Path.comp_assoc],
        hzS, rfl⟩

private lemma exists_last_mem_split {a b : V} (p : Path a b) {S : Set V} (ha : a ∈ S) :
    ∃ (x : V) (p₁ : Path a x) (p₂ : Path x b),
      p = p₁.comp p₂ ∧ x ∈ S ∧ ∀ z ∈ p₂.vertices.tail, z ∉ S := by
  classical
  induction p with
  | nil => exact ⟨a, Path.nil, Path.nil, rfl, ha, by simp⟩
  | @cons _ w p' e ih =>
    by_cases hw : w ∈ S
    · exact ⟨w, p'.cons e, Path.nil, (Path.comp_nil _).symm, hw, by simp⟩
    · obtain ⟨x, q₁, q₂, hp', hxS, htail⟩ := ih
      refine ⟨x, q₁, q₂.cons e, by rw [hp', Path.comp_cons], hxS, fun z hz ↦ ?_⟩
      rw [Path.vertices_cons, List.concat_eq_append, List.tail_append_of_ne_nil q₂.vertices_ne_nil,
        List.mem_append, List.mem_singleton] at hz
      exact hz.elim (htail z) fun hzw ↦ hzw ▸ hw

private lemma split_around_cycleClass (hdisj : HasDisjointCycles V) {C : CycleClass V}
    {a b : V} (p : Path a b) (h : ∃ x ∈ p.vertices, x ∈ C.vertices) :
    ∃ (x₁ x₂ : V) (p₁ : Path a x₁) (p₂ : Path x₁ x₂) (p₃ : Path x₂ b),
      p = p₁.comp (p₂.comp p₃) ∧ x₁ ∈ C.vertices ∧ x₂ ∈ C.vertices ∧
      (∀ z ∈ p₁.vertices.dropLast, z ∉ C.vertices) ∧
      (∀ z ∈ p₂.vertices, z ∈ C.vertices) ∧ (∀ z ∈ p₃.vertices.tail, z ∉ C.vertices) := by
  obtain ⟨x₁, p₁, p_rest, hp1, hx₁, hp1_av⟩ := exists_first_mem_split p h
  obtain ⟨x₂, p₂, p₃, hp2, hx₂, hp3_av⟩ := exists_last_mem_split p_rest hx₁
  refine ⟨x₁, x₂, p₁, p₂, p₃, by rw [hp1, hp2], hx₁, hx₂, hp1_av, fun z hz ↦ ?_, hp3_av⟩
  by_contra hz_not
  obtain ⟨_, q₁, q₂, _, hy_not, hq1_in⟩ :=
    exists_first_mem_split p₂ (S := C.verticesᶜ) ⟨z, hz, hz_not⟩
  cases q₁ with
  | nil => exact hy_not hx₁
  | @cons u _ q₁' e =>
    have hu_mem : u ∈ C.vertices := by
      have hu_in : u ∈ (q₁'.cons e).vertices.dropLast := by
        rw [Path.vertices_cons, List.concat_eq_append, List.dropLast_concat]
        exact Path.end_mem_vertices q₁'
      simpa using hq1_in u hu_in
    exact hdisj.not_reachable_of_hom_notMem hu_mem e hy_not
      (q₂.reachable.trans (C.reachable_of_mem_vertices hx₂ hu_mem))

private noncomputable def maxChainIn (S : Set (CycleClass V)) : ℕ :=
  sSup {r : ℕ | ∃ L : List (CycleClass V), IsCycleChain L ∧ (∀ C ∈ L, C ∈ S) ∧ L.length = r}

private lemma exists_chain_maxChainIn [Finite V] (hdisj : HasDisjointCycles V)
    (S : Set (CycleClass V)) :
    ∃ L : List (CycleClass V), IsCycleChain L ∧ (∀ C ∈ L, C ∈ S) ∧ L.length = maxChainIn S :=
  Nat.sSup_mem (s := {r : ℕ | ∃ L : List (CycleClass V),
    IsCycleChain L ∧ (∀ C ∈ L, C ∈ S) ∧ L.length = r})
    ⟨0, [], List.isChain_nil, by simp, rfl⟩
    ⟨Nat.card V, fun _ ⟨_, hL, _, hr⟩ ↦ hr ▸ hdisj.length_le_card_of_isCycleChain hL⟩

private lemma maxChainIn_before_after_le [Finite V] (hdisj : HasDisjointCycles V)
    {S : Set (CycleClass V)} {C : CycleClass V} (hC : C ∈ S) :
    maxChainIn {D ∈ S | D.Reaches C} + 1 + maxChainIn {D ∈ S | C.Reaches D} ≤ maxChainIn S := by
  obtain ⟨L₁, hL₁, hL₁S, hlen₁⟩ := exists_chain_maxChainIn hdisj {D ∈ S | D.Reaches C}
  obtain ⟨L₂, hL₂, hL₂S, hlen₂⟩ := exists_chain_maxChainIn hdisj {D ∈ S | C.Reaches D}
  have hchain : IsCycleChain (L₁ ++ C :: L₂) := by
    rw [isCycleChain_iff, List.isChain_append]
    refine ⟨hL₁, List.isChain_cons.mpr ⟨fun D hD ↦ (hL₂S D (List.mem_of_head? hD)).2, hL₂⟩,
      fun x hx y hy ↦ ?_⟩
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; subst hy
    exact (hL₁S x (List.mem_of_getLast? hx)).2
  have hle : (L₁ ++ C :: L₂).length ≤ maxChainIn S := le_csSup
    ⟨Nat.card V, fun _ ⟨_, hL, _, hr⟩ ↦ hr ▸ hdisj.length_le_card_of_isCycleChain hL⟩
    ⟨L₁ ++ C :: L₂, hchain, fun D hD ↦ (List.mem_append.mp hD).elim (fun h ↦ (hL₁S D h).1)
      fun h ↦ (List.mem_cons.mp h).elim (fun e ↦ e ▸ hC) fun h ↦ (hL₂S D h).1, rfl⟩
  simp only [List.length_append, List.length_cons, hlen₁, hlen₂] at hle; omega

private def boundedPathsIn [BEq V] (S : Set (CycleClass V)) (n : ℕ) :
    Set (TauCeti.Quiver.TotalPath V) :=
  {q | q.2.2.length ≤ n ∧
    ∀ C : CycleClass V, (∃ x ∈ C.vertices, 2 ≤ q.2.2.vertices.count x) → C ∈ S}

private lemma finite_boundedPathsIn [BEq V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    (S : Set (CycleClass V)) (n : ℕ) : (boundedPathsIn S n).Finite :=
  (TauCeti.Quiver.finite_setOf_length_le n).subset fun _ hq ↦ hq.1

private lemma count_le_one_of_dropLast_disjoint [BEq V] [LawfulBEq V] {a b y : V}
    (p : Path a b) (hy : y ∉ p.vertices.dropLast) : p.vertices.count y ≤ 1 := by
  rw [← Path.dropLast_append_end_eq p, List.count_append, List.count_singleton,
    List.count_eq_zero.mpr hy]; split_ifs <;> omega

private lemma mem_boundedPathsIn_reaches_of_avoid [BEq V] [LawfulBEq V] {C : CycleClass V}
    {x w : V} (hw : w ∈ C.vertices) (p : Path x w) {n : ℕ} (hp : p.length ≤ n)
    (hav : ∀ z ∈ p.vertices.dropLast, z ∉ C.vertices) :
    (⟨x, w, p⟩ : TauCeti.Quiver.TotalPath V) ∈ boundedPathsIn {E : CycleClass V | E.Reaches C} n :=
  ⟨hp, fun E ⟨y, hyE, hycnt⟩ ↦ ⟨fun hEC ↦ by
      have h1 := count_le_one_of_dropLast_disjoint p (fun hm ↦ hav y hm (hEC ▸ hyE))
      change 2 ≤ p.vertices.count y at hycnt; omega, y, hyE, w, hw, by
    change 2 ≤ p.vertices.count y at hycnt
    obtain ⟨_, s₂, _⟩ := p.exists_eq_comp_of_mem_vertices
      (List.count_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hycnt))
    exact ⟨s₂⟩⟩⟩

private lemma ncard_splitSet_le [BEq V] [LawfulBEq V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    (hdisj : HasDisjointCycles V) (S : Set (CycleClass V)) (C : CycleClass V) (n : ℕ) :
    ({q ∈ boundedPathsIn S n | ∃ x ∈ q.2.2.vertices, x ∈ C.vertices}).ncard ≤
      (boundedPathsIn {D ∈ S | D.Reaches C} n).ncard * (n + 1) *
        (boundedPathsIn {D ∈ S | C.Reaches D} n).ncard := by
  classical
  let Sb := {D ∈ S | D.Reaches C}; let Sa := {D ∈ S | C.Reaches D}
  let splitSet : Set (TauCeti.Quiver.TotalPath V) :=
    {q ∈ boundedPathsIn S n | ∃ x ∈ q.2.2.vertices, x ∈ C.vertices}
  have hex_decomp : ∀ q : splitSet,
      ∃ (p₁ : boundedPathsIn Sb n) (k : Fin (n + 1)) (p₃ : boundedPathsIn Sa n)
        (p₂ : Path p₁.1.2.1 p₃.1.1), p₂.length = k.1 ∧ (∀ z ∈ p₂.vertices, z ∈ C.vertices) ∧
        q.1 = ⟨p₁.1.1, p₃.1.2.1, p₁.1.2.2.comp (p₂.comp p₃.1.2.2)⟩ := by
    rintro ⟨⟨a, b, p⟩, hqS, hvisit⟩; have hplen : p.length ≤ n := hqS.1
    obtain ⟨x₁, x₂, p₁, p₂, p₃, hp_eq, hx₁, hx₂, hp1_av, hp2_in, hp3_av⟩ :=
      split_around_cycleClass hdisj p hvisit
    have hlen_eq : p.length = p₁.length + p₂.length + p₃.length := by
      rw [hp_eq, Path.length_comp, Path.length_comp]; omega
    have hp₁_mem : (⟨a, x₁, p₁⟩ : TauCeti.Quiver.TotalPath V) ∈ boundedPathsIn Sb n := by
      have hrb := mem_boundedPathsIn_reaches_of_avoid hx₁ p₁ (Nat.le_trans (by omega) hplen) hp1_av
      exact ⟨hrb.1, fun D ⟨y, hyD, hycnt⟩ ↦ ⟨hqS.2 D ⟨y, hyD, hycnt.trans
        (hp_eq ▸ count_vertices_le_comp_left p₁ (p₂.comp p₃) y)⟩, hrb.2 D ⟨y, hyD, hycnt⟩⟩⟩
    have hp₃_mem : (⟨x₂, b, p₃⟩ : TauCeti.Quiver.TotalPath V) ∈ boundedPathsIn Sa n := by
      refine ⟨show p₃.length ≤ n by omega, fun D ⟨y, hyD, hycnt⟩ ↦ ?_⟩
      change 2 ≤ p₃.vertices.count y at hycnt
      have hy_p : 2 ≤ p.vertices.count y := hycnt.trans (by
        have hle : p₃.vertices.count y ≤ ((p₁.comp p₂).comp p₃).vertices.count y := by
          rw [Path.vertices_comp, List.count_append]; exact Nat.le_add_left _ _
        rwa [Path.comp_assoc, ← hp_eq] at hle)
      refine ⟨hqS.2 D ⟨y, hyD, hy_p⟩, ?_, x₂, hx₂, y, hyD, ?_⟩
      · rintro rfl; have hle1 : p₃.vertices.count y ≤ 1 := by
          cases hvs : p₃.vertices with
          | nil => exact absurd hvs p₃.vertices_ne_nil
          | cons _ vs =>
            rw [List.count_cons, List.count_eq_zero.mpr fun hm ↦
              hp3_av y (by rw [hvs]; exact hm) hyD]; split_ifs <;> omega
        omega
      · obtain ⟨s₁, _, _⟩ := p₃.exists_eq_comp_of_mem_vertices
          (List.count_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hycnt))
        exact ⟨s₁⟩
    exact ⟨⟨⟨a, x₁, p₁⟩, hp₁_mem⟩, ⟨p₂.length, by omega⟩,
      ⟨⟨x₂, b, p₃⟩, hp₃_mem⟩, p₂, rfl, hp2_in, by simp [hp_eq]⟩
  let enc : splitSet → boundedPathsIn Sb n × Fin (n + 1) × boundedPathsIn Sa n :=
    fun q ↦ (Classical.choose (hex_decomp q),
      Classical.choose (Classical.choose_spec (hex_decomp q)),
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_decomp q))))
  have henc_inj : Function.Injective enc := fun q₁ q₂ heq ↦ by
    rcases Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_decomp q₁)))
      with ⟨p₂, hp₂_len, hp₂_in, hq₁_eq⟩
    rcases Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_decomp q₂)))
      with ⟨p₂', hp₂'_len, hp₂'_in, hq₂_eq⟩
    have hEqVal : ∀ {A₁ A₂ : boundedPathsIn Sb n} {k₁ k₂ : Fin (n + 1)}
        {B₁ B₂ : boundedPathsIn Sa n} (p₂ : Path A₁.1.2.1 B₁.1.1) (p₂' : Path A₂.1.2.1 B₂.1.1),
        A₁ = A₂ → k₁ = k₂ → B₁ = B₂ → p₂.length = k₁.1 → p₂'.length = k₂.1 →
        (∀ z ∈ p₂.vertices, z ∈ C.vertices) → (∀ z ∈ p₂'.vertices, z ∈ C.vertices) →
        (⟨A₁.1.1, B₁.1.2.1, A₁.1.2.2.comp (p₂.comp B₁.1.2.2)⟩ : TauCeti.Quiver.TotalPath V) =
          ⟨A₂.1.1, B₂.1.2.1, A₂.1.2.2.comp (p₂'.comp B₂.1.2.2)⟩ := by
      rintro A₁ _ k₁ _ B₁ _ p₂ p₂' rfl rfl rfl hl₁ hl₂ hi₁ hi₂
      obtain ⟨_, hp₂_heq⟩ := path_eq_of_mem_cycleClass_of_length_eq hdisj p₂.length p₂ p₂' rfl
        (hl₁.trans hl₂.symm).symm hi₁ hi₂
      obtain rfl := eq_of_heq hp₂_heq; rfl
    exact Subtype.ext <| hq₁_eq.trans <|
      (hEqVal p₂ p₂' (congrArg Prod.fst heq) (congrArg (fun z ↦ z.2.1) heq)
        (congrArg (fun z ↦ z.2.2) heq) hp₂_len hp₂'_len hp₂_in hp₂'_in).trans hq₂_eq.symm
  have _ : Finite (boundedPathsIn Sb n) := (finite_boundedPathsIn Sb n).to_subtype
  have _ : Finite (boundedPathsIn Sa n) := (finite_boundedPathsIn Sa n).to_subtype
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  calc Nat.card splitSet
      ≤ Nat.card (boundedPathsIn Sb n × Fin (n + 1) × boundedPathsIn Sa n) :=
        Nat.card_le_card_of_injective enc henc_inj
    _ = Nat.card (boundedPathsIn Sb n) * (n + 1) * Nat.card (boundedPathsIn Sa n) := by
        rw [Nat.card_prod, Nat.card_prod, Nat.card_fin]; ring

private lemma ncard_biUnion_le {α β : Type*} (F : Finset α) (f : α → Set β)
    (hf : ∀ a ∈ F, (f a).Finite) : (⋃ a ∈ (F : Set α), f a).ncard ≤ ∑ a ∈ F, (f a).ncard := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (ih fun b hb ↦ hf b (by simp [hb])) _)

private lemma exists_const_ncard_boundedPathsIn_le [BEq V] [LawfulBEq V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] (hdisj : HasDisjointCycles V) (S : Set (CycleClass V)) :
    ∃ K : ℕ, ∀ n : ℕ, (boundedPathsIn S n).ncard ≤ K * (n + 1) ^ maxChainIn S := by
  classical
  have _ : Finite (CycleClass V) := hdisj.finite_cycleClass
  let _ := Fintype.ofFinite (CycleClass V); let _ := Fintype.ofFinite V
  let nodupSet : Set (TauCeti.Quiver.TotalPath V) := {q | q.2.2.vertices.Nodup}
  have hnodup_fin : nodupSet.Finite :=
    (TauCeti.Quiver.finite_setOf_length_lt (Fintype.card V)).subset fun q hq ↦ by
      have hle := List.Nodup.length_le_card hq
      rw [Path.vertices_length] at hle; exact Nat.lt_of_succ_le hle
  suffices ∀ (r : ℕ) (S : Set (CycleClass V)), maxChainIn S = r →
      ∃ K : ℕ, ∀ n : ℕ, (boundedPathsIn S n).ncard ≤ K * (n + 1) ^ r from
    this (maxChainIn S) S rfl
  intro r; induction r using Nat.strong_induction_on with | _ r ih =>
    intro S hr; let Sfin : Finset (CycleClass V) := Finset.univ.filter (· ∈ S)
    have hC_sub : ∀ C ∈ Sfin,
        maxChainIn {D ∈ S | D.Reaches C} + 1 + maxChainIn {D ∈ S | C.Reaches D} ≤ r := fun C hC ↦
      hr ▸ maxChainIn_before_after_le hdisj (Finset.mem_filter.mp hC).2
    choose K₁ hK₁ using fun C (hC : C ∈ Sfin) ↦
      ih _ (by have := hC_sub C hC; omega) {D ∈ S | D.Reaches C} rfl
    choose K₂ hK₂ using fun C (hC : C ∈ Sfin) ↦
      ih _ (by have := hC_sub C hC; omega) {D ∈ S | C.Reaches D} rfl
    refine ⟨nodupSet.ncard + ∑ C ∈ Sfin.attach, K₁ C.1 C.2 * K₂ C.1 C.2, fun n ↦ ?_⟩
    let splitSet (C : CycleClass V) : Set (TauCeti.Quiver.TotalPath V) :=
      {q ∈ boundedPathsIn S n | ∃ x ∈ q.2.2.vertices, x ∈ C.vertices}
    have hcover : boundedPathsIn S n ⊆
        nodupSet ∪ ⋃ C ∈ (Sfin : Set (CycleClass V)), splitSet C := fun q hq ↦ by
      by_cases hnd : q.2.2.vertices.Nodup
      · exact Or.inl hnd
      · obtain ⟨C, y, hyC, hcnt⟩ := exists_cycleClass_two_le_count q.2.2 hnd
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hq.2 C ⟨y, hyC, hcnt⟩⟩, hq, y, List.count_pos_iff.mp (by omega), hyC⟩)
    have hsplit_fin : ∀ C ∈ Sfin, (splitSet C).Finite := fun C _ ↦
      (finite_boundedPathsIn S n).subset fun _ h ↦ h.1
    have hsplit_le : ∀ C (hC : C ∈ Sfin),
        (splitSet C).ncard ≤ K₁ C hC * K₂ C hC * (n + 1) ^ r := fun C hC ↦ by
      have h1 := (ncard_splitSet_le hdisj S C n).trans
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (hK₁ C hC n)) (hK₂ C hC n))
      have hpow : (n + 1) ^ maxChainIn {D ∈ S | D.Reaches C} * (n + 1) *
          (n + 1) ^ maxChainIn {D ∈ S | C.Reaches D} ≤ (n + 1) ^ r := by
        rw [← pow_succ, ← pow_add]; exact Nat.pow_le_pow_right (Nat.succ_pos n) (hC_sub C hC)
      calc (splitSet C).ncard
          ≤ K₁ C hC * K₂ C hC * ((n + 1) ^ maxChainIn {D ∈ S | D.Reaches C} * (n + 1) *
              (n + 1) ^ maxChainIn {D ∈ S | C.Reaches D}) := by linarith [h1]
        _ ≤ K₁ C hC * K₂ C hC * (n + 1) ^ r := Nat.mul_le_mul_left _ hpow
    calc (boundedPathsIn S n).ncard
        ≤ (nodupSet ∪ ⋃ C ∈ (Sfin : Set (CycleClass V)), splitSet C).ncard :=
          Set.ncard_le_ncard hcover
            (hnodup_fin.union (Sfin.finite_toSet.biUnion fun C hC ↦ hsplit_fin C hC))
      _ ≤ nodupSet.ncard + (⋃ C ∈ (Sfin : Set (CycleClass V)), splitSet C).ncard :=
          Set.ncard_union_le _ _
      _ ≤ nodupSet.ncard + ∑ C ∈ Sfin, (splitSet C).ncard :=
          Nat.add_le_add_left (ncard_biUnion_le Sfin splitSet hsplit_fin) _
      _ ≤ nodupSet.ncard * (n + 1) ^ r +
            ∑ C ∈ Sfin.attach, (K₁ C.1 C.2 * K₂ C.1 C.2 * (n + 1) ^ r) := by
          rw [← Finset.sum_attach (f := fun C ↦ (splitSet C).ncard)]
          exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos n)))
            (Finset.sum_le_sum fun C _ ↦ hsplit_le C.1 C.2)
      _ = (nodupSet.ncard + ∑ C ∈ Sfin.attach, K₁ C.1 C.2 * K₂ C.1 C.2) * (n + 1) ^ r := by
          rw [← Finset.sum_mul, add_mul]

private lemma noExit_unique_star {C : CycleClass V} (hno : ¬ C.HasExit) {u : V}
    (hu : u ∈ C.vertices) : ∃ s₀ : Star u, ∀ s : Star u, s = s₀ := by
  obtain ⟨c, hc, rfl⟩ := CycleClass.exists_rep_at hu
  obtain ⟨y, e, q, hc_eq⟩ := firstArrow_pos c hc.length_pos
  refine ⟨⟨y, e⟩, fun ⟨z, f⟩ ↦ ?_⟩; by_contra hne
  exact hno (hc_eq ▸ (Path.hasExit_comp e.toPath q).mpr
    (Or.inl ((Path.hasExit_toPath e).mpr ⟨z, f, hne⟩)))

private lemma noExit_unique_inArrow {C : CycleClass V} (hno : ¬ C.HasExit) {w : V}
    (hw : w ∈ C.vertices) :
    ∃ (x₀ : V) (e₀ : x₀ ⟶ w), x₀ ∈ C.vertices ∧
      (∀ (x : V) (e : x ⟶ w), x ∈ C.vertices → (⟨x, w, e⟩ : Quiver.Total V) = ⟨x₀, w, e₀⟩) := by
  obtain ⟨c, hc, rfl⟩ := CycleClass.exists_rep_at hw
  obtain ⟨x₀, c', e₀, hce⟩ := (Path.length_ne_zero_iff_eq_cons c).mp hc.length_pos.ne'
  have hx₀ : x₀ ∈ (CycleClass.mk c hc).vertices := by
    rw [CycleClass.mem_vertices_mk, hce, Path.mem_vertices_cons]
    exact Or.inl (Path.end_mem_vertices c')
  refine ⟨x₀, e₀, hx₀, fun x e hx ↦ ?_⟩
  have hx_dl : x ∈ c'.vertices := by
    have hmem : x ∈ c.vertices := hx
    rw [← Path.dropLast_append_end_eq c, List.mem_append, List.mem_singleton] at hmem
    have := hmem.elim id fun hxw ↦ hxw ▸ start_mem_dropLast hc.length_pos
    simpa [hce, Path.vertices_cons] using this
  obtain ⟨p₁, p₂, hp_comp⟩ := c'.exists_eq_comp_of_mem_vertices hx_dl
  have hc_decomp : c = p₁.comp (p₂.cons e₀) := by rw [hce, hp_comp, Path.comp_cons]
  obtain ⟨y, f, q', hq_eq⟩ := firstArrow_pos (p₂.cons e₀) (by simp)
  obtain ⟨s₀, hs₀⟩ := noExit_unique_star (C := CycleClass.mk c hc) hno hx
  obtain ⟨rfl, hf⟩ := Sigma.mk.inj ((hs₀ ⟨w, e⟩).trans (hs₀ ⟨y, f⟩).symm)
  obtain rfl := eq_of_heq hf
  have hcyc : ((p₂.cons e₀).comp p₁).IsCycle :=
    (Path.isCycle_comp_comm p₁ (p₂.cons e₀)).mp (hc_decomp ▸ hc)
  have hq'_len : q'.length = 0 := by
    by_contra hq0
    by_cases hp0 : p₁.length = 0
    · obtain rfl : w = x := Path.eq_of_length_zero p₁ hp0
      obtain rfl : p₁ = Path.nil := (Path.length_eq_zero_iff p₁).mp hp0
      rw [Path.comp_nil] at hcyc; have hnd := hcyc.2
      rw [← hq_eq, Path.vertices_comp, Path.vertices_toPath,
        List.dropLast_append_of_ne_nil q'.vertices_ne_nil] at hnd
      exact (List.nodup_cons.mp (by simpa using hnd : (w :: q'.vertices.dropLast).Nodup)).1
        (start_mem_dropLast (Nat.pos_of_ne_zero hq0))
    · have hnd := hcyc.2
      rw [← hq_eq, Path.comp_assoc, Path.vertices_comp, Path.vertices_toPath,
        List.dropLast_append_of_ne_nil (Path.comp q' p₁).vertices_ne_nil,
        Path.vertices_comp, List.dropLast_append_of_ne_nil p₁.vertices_ne_nil] at hnd
      exact (List.nodup_append.mp (List.nodup_cons.mp
        (by simpa using hnd : (x :: (q'.vertices.dropLast ++ p₁.vertices.dropLast)).Nodup)).2).2.2
        w (start_mem_dropLast (Nat.pos_of_ne_zero hq0)) w
        (start_mem_dropLast (Nat.pos_of_ne_zero hp0)) rfl
  obtain rfl : q' = Path.nil := (Path.length_eq_zero_iff q').mp hq'_len
  rw [Path.comp_nil] at hq_eq; have hqe : p₂.cons e₀ = Path.nil.cons e := hq_eq.symm
  obtain rfl := Path.obj_eq_of_cons_eq_cons hqe
  obtain rfl := eq_of_heq (Path.hom_heq_of_cons_eq_cons hqe); rfl

private def IsNoExitReduced {u v w : V} (α : Path u w) (β : Path v w) : Prop :=
  ∀ C : CycleClass V, ¬ C.HasExit → w ∈ C.vertices →
    (∀ z ∈ α.vertices.dropLast, z ∉ C.vertices) ∨ (∀ z ∈ β.vertices.dropLast, z ∉ C.vertices)

private lemma exists_noExitReduced_eq (k : Type w) [CommRing k] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {u v w : V} (α : Path u w) (β : Path v w) :
    ∃ (w' : V) (α' : Path u w') (β' : Path v w'),
      α'.length + β'.length ≤ α.length + β.length ∧
      IsNoExitReduced α' β' ∧ normalFormMonomial k α β = normalFormMonomial k α' β' := by
  suffices ∀ (m : ℕ) {w : V} (α : Path u w) (β : Path v w), α.length + β.length = m →
      ∃ (w' : V) (α' : Path u w') (β' : Path v w'),
        α'.length + β'.length ≤ m ∧ IsNoExitReduced α' β' ∧
        normalFormMonomial k α β = normalFormMonomial k α' β' from
    this (α.length + β.length) α β rfl
  intro m; induction m using Nat.strong_induction_on with | _ m ih =>
    intro w α β hlen; by_cases hred : IsNoExitReduced α β
    · exact ⟨w, α, β, hlen.le, hred, rfl⟩
    · simp only [IsNoExitReduced, not_forall, not_or] at hred
      obtain ⟨C, hno, hwC, hα_hit, hβ_hit⟩ := hred; push Not at hα_hit hβ_hit
      obtain ⟨z₁, hz₁_dl, hz₁C⟩ := hα_hit; obtain ⟨z₂, hz₂_dl, hz₂C⟩ := hβ_hit
      cases α with
      | nil => simp at hz₁_dl
      | @cons x₁ _ α₁ e₁ =>
        cases β with
        | nil => simp at hz₂_dl
        | @cons x₂ _ β₁ e₂ =>
          rw [Path.vertices_cons, List.concat_eq_append, List.dropLast_concat] at hz₁_dl hz₂_dl
          obtain ⟨_, q₁, _⟩ := α₁.exists_eq_comp_of_mem_vertices hz₁_dl
          obtain ⟨_, q₂, _⟩ := β₁.exists_eq_comp_of_mem_vertices hz₂_dl
          have hx₁C := (CycleClass.isHereditarySet_vertices_of_not_hasExit hno).mem_of_path hz₁C q₁
          have hx₂C := (CycleClass.isHereditarySet_vertices_of_not_hasExit hno).mem_of_path hz₂C q₂
          obtain ⟨_, _, _, huniq⟩ := noExit_unique_inArrow hno hwC
          obtain ⟨rfl, _, he⟩ :=
            Quiver.Total.mk.inj ((huniq x₁ e₁ hx₁C).trans (huniq x₂ e₂ hx₂C).symm)
          obtain rfl := eq_of_heq he; obtain ⟨s₀, hs₀⟩ := noExit_unique_star hno hx₁C
          have hreg : IsRegularVertex x₁ :=
            isRegularVertex_iff_nonempty_star.mpr ⟨⟨⟨w, e₁⟩⟩, inferInstance⟩
          let _ := Fintype.ofFinite (Star x₁)
          have hck2 : ghostArrow k e₁ * arrow k e₁ = vertex k x₁ := by
            rw [vertex_eq_sum_star k hreg, Finset.sum_eq_single (⟨w, e₁⟩ : Star x₁)]
            · intro s _ hs; exact absurd ((hs₀ s).trans (hs₀ ⟨w, e₁⟩).symm) hs
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          have hmon : normalFormMonomial k (α₁.cons e₁) (β₁.cons e₁) =
              normalFormMonomial k α₁ β₁ := by
            rw [normalFormMonomial_def, normalFormMonomial_def, ghostPath_cons, realPath_cons,
              mul_assoc, ← mul_assoc (ghostArrow k e₁), hck2, ← mul_assoc]
            have hgv : ghostPath k β₁ * vertex k x₁ = ghostPath k β₁ := by
              cases β₁ with
              | nil => rw [ghostPath_nil, vertex_mul_self]
              | cons _ _ => rw [ghostPath_cons, mul_assoc, ghostArrow_mul_vertex]
            rw [hgv]
          have hlt : α₁.length + β₁.length < m := by simp only [Path.length_cons] at hlen; omega
          obtain ⟨w', α', β', hle', hred', heq'⟩ := ih (α₁.length + β₁.length) hlt α₁ β₁ rfl
          exact ⟨w', α', β', hle'.trans hlt.le, hred', hmon.trans heq'⟩

/-- **Polynomial GK-dimension upper bound for quivers with disjoint cycles**: if `V` is a finite
quiver satisfying `HasDisjointCycles V` and `k` is a field, then
`Algebra.gkDim k (LeavittPathAlgebra k V) ≤ max (2 d₁ - 1) (2 d₂)`. -/
theorem gkDim_le_of_hasDisjointCycles (k : Type w) [Field k] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] (hdisj : HasDisjointCycles V) :
    Algebra.gkDim k (LeavittPathAlgebra k V) ≤
      (((max (2 * (maxCycleChainLength V : ℤ) - 1) (2 * (maxExitCycleChainLength V : ℤ)) : ℤ) :
        ℝ) : EReal) := by
  classical
  let d₁ := maxCycleChainLength V; let d₂ := maxExitCycleChainLength V
  let D := max (2 * d₁ - 1) (2 * d₂)
  have hD_cast : (((D : ℕ) : ℝ) : EReal) =
      (((max (2 * (d₁ : ℤ) - 1) (2 * (d₂ : ℤ)) : ℤ) : ℝ) : EReal) := by
    refine congrArg (fun z : ℤ ↦ ((z : ℝ) : EReal)) ?_; dsimp only [D]
    rcases Nat.eq_zero_or_pos d₁ with hd₁ | hd₁
    · simp only [hd₁, mul_zero, Nat.zero_sub, Nat.zero_max, Int.ofNat_zero, zero_sub]
      exact (max_eq_right (by omega : (-1 : ℤ) ≤ 2 * (d₂ : ℤ))).symm
    · omega
  change Algebra.gkDim k (LeavittPathAlgebra k V) ≤ _; rw [← hD_cast]
  have _ := normalFormFilt_isRingFiltration k (V := V)
  have _ := normalFormFilt_isExhaustive k (V := V)
  let _ := Fintype.ofFinite V; have _ : Finite (CycleClass V) := hdisj.finite_cycleClass
  let _ := Fintype.ofFinite (CycleClass V)
  let S_exit : Set (CycleClass V) := {C : CycleClass V | C.HasExit}
  have hmax_exit : maxChainIn S_exit ≤ d₂ := by
    obtain ⟨L, hL, hLS, hlen⟩ := exists_chain_maxChainIn hdisj S_exit; rw [← hlen]
    exact hdisj.length_le_maxExitCycleChainLength ⟨hL, fun C hC ↦ hLS C (List.mem_of_getLast? hC)⟩
  have hmax_univ : maxChainIn (Set.univ : Set (CycleClass V)) ≤ d₁ := by
    obtain ⟨L, hL, _, hlen⟩ := exists_chain_maxChainIn hdisj Set.univ
    rw [← hlen]; exact hdisj.length_le_maxCycleChainLength hL
  obtain ⟨K_exit, hK_exit⟩ := exists_const_ncard_boundedPathsIn_le hdisj S_exit
  obtain ⟨K_univ, hK_univ⟩ := exists_const_ncard_boundedPathsIn_le hdisj Set.univ
  choose K_bef hK_bef_spec using fun C : CycleClass V ↦
    exists_const_ncard_boundedPathsIn_le hdisj {E : CycleClass V | E.Reaches C}
  let K_w : V → ℕ := fun w ↦
    if h : ∃ C : CycleClass V, ¬ C.HasExit ∧ w ∈ C.vertices then
      2 * K_univ * K_bef (Classical.choose h)
    else K_exit * K_exit
  let K_tot : ℕ := 1 + ∑ w : V, K_w w
  have hfinrank_le : ∀ n : ℕ, Module.finrank k (normalFormFilt k V n) ≤ K_tot * (n + 1) ^ D := by
    intro n
    let RedSet (w : V) : Set (TauCeti.Quiver.TotalPath V × TauCeti.Quiver.TotalPath V) :=
      {pq | pq.1.2.1 = w ∧ pq.2.2.1 = w ∧ pq.1.2.2.length + pq.2.2.2.length ≤ n ∧
        ∀ (h1 : pq.1.2.1 = w) (h2 : pq.2.2.1 = w),
          IsNoExitReduced (h1 ▸ pq.1.2.2) (h2 ▸ pq.2.2.2)}
    have hRed_fin : ∀ w : V, (RedSet w).Finite := fun w ↦
      ((TauCeti.Quiver.finite_setOf_length_le n).prod
        (TauCeti.Quiver.finite_setOf_length_le n)).subset fun pq hpq ↦ by
          have h1 : pq.1.2.2.length + pq.2.2.2.length ≤ n := hpq.2.2.1
          exact ⟨Nat.le_trans (Nat.le_add_right _ _) h1, Nat.le_trans (Nat.le_add_left _ _) h1⟩
    have hRed_card : ∀ w : V, (RedSet w).ncard ≤ K_w w * (n + 1) ^ D := fun w ↦ by
      by_cases hw : ∃ C : CycleClass V, ¬ C.HasExit ∧ w ∈ C.vertices
      · let C₀ := Classical.choose hw; have hC₀_no := (Classical.choose_spec hw).1
        have hC₀_w := (Classical.choose_spec hw).2; let Sb := {E : CycleClass V | E.Reaches C₀}
        have hmax_bef : maxChainIn Sb ≤ d₁ - 1 := by
          have hsub := maxChainIn_before_after_le hdisj (S := Set.univ) (Set.mem_univ C₀)
          have hEq : {E ∈ (Set.univ : Set (CycleClass V)) | E.Reaches C₀} = Sb := by
            ext E; simp [Sb]
          rw [hEq] at hsub; omega
        let A_set := boundedPathsIn Sb n ×ˢ boundedPathsIn (Set.univ : Set (CycleClass V)) n
        let B_set := boundedPathsIn (Set.univ : Set (CycleClass V)) n ×ˢ boundedPathsIn Sb n
        have hsub : RedSet w ⊆ A_set ∪ B_set := by
          rintro ⟨⟨u, w₁, α⟩, ⟨v, w₂, β⟩⟩ ⟨hw₁, hw₂, hlen, hred⟩
          dsimp only at hw₁ hw₂ hlen; cases hw₁; cases hw₂
          have hαn := Nat.le_trans (Nat.le_add_right _ _) hlen
          have hβn := Nat.le_trans (Nat.le_add_left _ _) hlen
          rcases hred rfl rfl C₀ hC₀_no hC₀_w with hα_av | hβ_av
          · exact Or.inl ⟨mem_boundedPathsIn_reaches_of_avoid hC₀_w α hαn hα_av,
              ⟨hβn, fun _ _ ↦ trivial⟩⟩
          · exact Or.inr ⟨⟨hαn, fun _ _ ↦ trivial⟩,
              mem_boundedPathsIn_reaches_of_avoid hC₀_w β hβn hβ_av⟩
        have hpow_le : (n + 1) ^ maxChainIn Sb *
            (n + 1) ^ maxChainIn (Set.univ : Set (CycleClass V)) ≤ (n + 1) ^ D := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (Nat.succ_pos n)
            ((by omega : _ ≤ 2 * d₁ - 1).trans (le_max_left _ _))
        have h1 : (RedSet w).ncard ≤
            2 * ((boundedPathsIn Sb n).ncard *
              (boundedPathsIn (Set.univ : Set (CycleClass V)) n).ncard) :=
          ((Set.ncard_le_ncard hsub (((finite_boundedPathsIn Sb n).prod
            (finite_boundedPathsIn Set.univ n)).union ((finite_boundedPathsIn Set.univ n).prod
              (finite_boundedPathsIn Sb n)))).trans (Set.ncard_union_le _ _)).trans_eq
            (by rw [Set.ncard_prod, Set.ncard_prod]; ring)
        have h2 : 2 * ((boundedPathsIn Sb n).ncard *
            (boundedPathsIn (Set.univ : Set (CycleClass V)) n).ncard) ≤
            2 * K_univ * K_bef C₀ * ((n + 1) ^ maxChainIn Sb *
              (n + 1) ^ maxChainIn (Set.univ : Set (CycleClass V))) := by
          have := Nat.mul_le_mul (hK_bef_spec C₀ n) (hK_univ n); nlinarith
        rw [show K_w w = 2 * K_univ * K_bef C₀ from dite_eq_left hw]
        exact h1.trans (h2.trans (Nat.mul_le_mul_left _ hpow_le))
      · have hsub : RedSet w ⊆ boundedPathsIn S_exit n ×ˢ boundedPathsIn S_exit n := by
          rintro ⟨⟨u, w₁, α⟩, ⟨v, w₂, β⟩⟩ ⟨hw₁, hw₂, hlen, _⟩
          dsimp only at hw₁ hw₂ hlen; cases hw₁; cases hw₂
          have hmem : ∀ {x : V} (p : Path x w), p.length ≤ n →
              (⟨x, w, p⟩ : TauCeti.Quiver.TotalPath V) ∈ boundedPathsIn S_exit n := fun p hp ↦
            ⟨hp, fun C ⟨y, hyC, hycnt⟩ ↦ by
              by_contra hno; change 2 ≤ p.vertices.count y at hycnt
              obtain ⟨_, s₂, _⟩ := p.exists_eq_comp_of_mem_vertices
                (List.count_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hycnt))
              exact hw ⟨C, hno,
                (CycleClass.isHereditarySet_vertices_of_not_hasExit hno).mem_of_path hyC s₂⟩⟩
          exact ⟨hmem α (Nat.le_trans (Nat.le_add_right _ _) hlen),
            hmem β (Nat.le_trans (Nat.le_add_left _ _) hlen)⟩
        have hpow_le : (n + 1) ^ maxChainIn S_exit * (n + 1) ^ maxChainIn S_exit ≤ (n + 1) ^ D := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (Nat.succ_pos n)
            ((by omega : _ ≤ 2 * d₂).trans (le_max_right _ _))
        have h1 := (Set.ncard_le_ncard hsub
          ((finite_boundedPathsIn S_exit n).prod (finite_boundedPathsIn S_exit n))).trans_eq
          (Set.ncard_prod)
        have h2 : (boundedPathsIn S_exit n).ncard * (boundedPathsIn S_exit n).ncard ≤
            K_exit * K_exit * ((n + 1) ^ maxChainIn S_exit * (n + 1) ^ maxChainIn S_exit) := by
          have := Nat.mul_le_mul (hK_exit n) (hK_exit n); nlinarith
        rw [show K_w w = K_exit * K_exit from dite_eq_right hw]
        exact h1.trans (h2.trans (Nat.mul_le_mul_left _ hpow_le))
    let AllRed : Set (Σ w : V, TauCeti.Quiver.TotalPath V × TauCeti.Quiver.TotalPath V) :=
      ⋃ w : V, (fun pq ↦ (⟨w, pq⟩ : Σ w : V, _)) '' RedSet w
    have hAllRed_fin : AllRed.Finite := Set.finite_iUnion fun w ↦ (hRed_fin w).image _
    let evalPair : (Σ w : V, TauCeti.Quiver.TotalPath V × TauCeti.Quiver.TotalPath V) →
        LeavittPathAlgebra k V := fun x ↦
      if h : x.2.1.2.1 = x.1 ∧ x.2.2.2.1 = x.1 then
        normalFormMonomial k (h.1 ▸ x.2.1.2.2) (h.2 ▸ x.2.2.2.2)
      else 0
    have hspan_le : normalFormFilt k V n ≤ Submodule.span k (evalPair '' AllRed) := by
      rw [normalFormFilt_def, Submodule.span_le]; rintro _ ⟨u, v, w, α, β, hle, rfl⟩
      obtain ⟨w', α', β', hle', hred', heq'⟩ := exists_noExitReduced_eq k α β; rw [heq']
      exact Submodule.subset_span ⟨⟨w', ⟨u, w', α'⟩, ⟨v, w', β'⟩⟩, Set.mem_iUnion.mpr
        ⟨w', ⟨⟨u, w', α'⟩, ⟨v, w', β'⟩⟩, ⟨rfl, rfl, hle'.trans hle, fun _ _ ↦ hred'⟩, rfl⟩,
        by simp [evalPair]⟩
    have hAllRed_card : AllRed.ncard ≤ ∑ w : V, (RedSet w).ncard := by
      simpa [AllRed] using (ncard_biUnion_le Finset.univ
        (fun w ↦ (fun pq ↦ (⟨w, pq⟩ : Σ w : V, _)) '' RedSet w)
        fun w _ ↦ (hRed_fin w).image _).trans
        (Finset.sum_le_sum fun w _ ↦ Set.ncard_image_le (hRed_fin w))
    have hImg_fin : (evalPair '' AllRed).Finite := hAllRed_fin.image evalPair
    let _ : Fintype (evalPair '' AllRed) := hImg_fin.fintype
    have _ : Module.Finite k (Submodule.span k (evalPair '' AllRed)) :=
      Module.Finite.span_of_finite k hImg_fin
    calc Module.finrank k (normalFormFilt k V n)
        ≤ Module.finrank k (Submodule.span k (evalPair '' AllRed)) :=
          Submodule.finrank_mono hspan_le
      _ ≤ (evalPair '' AllRed).toFinset.card := finrank_span_le_card _
      _ = (evalPair '' AllRed).ncard := (Set.ncard_eq_toFinset_card _ hImg_fin).symm
      _ ≤ AllRed.ncard := Set.ncard_image_le hAllRed_fin
      _ ≤ ∑ w : V, (RedSet w).ncard := hAllRed_card
      _ ≤ ∑ w : V, (K_w w * (n + 1) ^ D) := Finset.sum_le_sum fun w _ ↦ hRed_card w
      _ = (∑ w : V, K_w w) * (n + 1) ^ D := (Finset.sum_mul ..).symm
      _ ≤ K_tot * (n + 1) ^ D := Nat.mul_le_mul_right _ (by dsimp only [K_tot]; omega)
  refine Algebra.gkDim_le_of_filtration (normalFormFilt k V) (normalFormFilt_finite k)
    (Nat.cast_nonneg D) ⟨(K_tot : ℝ) * (2 : ℝ) ^ D, by positivity, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  calc (Module.finrank k (normalFormFilt k V n) : ℝ)
      ≤ ((K_tot * (n + 1) ^ D : ℕ) : ℝ) := Nat.cast_le.mpr (hfinrank_le n)
    _ = (K_tot : ℝ) * ((n : ℝ) + 1) ^ D := by push_cast; rfl
    _ ≤ (K_tot : ℝ) * (2 * (n : ℝ)) ^ D := by gcongr; linarith
    _ = ((K_tot : ℝ) * (2 : ℝ) ^ D) * (n : ℝ) ^ (D : ℝ) := by
        rw [mul_pow, Real.rpow_natCast, mul_assoc]
end PolynomialUpperBound

/-! ### 3. Sharp polynomial lower bounds along cycle chains -/

section PolynomialLowerBounds
variable {V : Type u} [Quiver.{v} V]

private lemma pairwise_reaches_of_chain (hdisj : HasDisjointCycles V)
    {L : List (CycleClass V)} (hL : IsCycleChain L) : L.Pairwise CycleClass.Reaches := by
  induction L with
  | nil => exact .nil
  | cons C L ih =>
    rw [isCycleChain_iff, List.isChain_cons] at hL
    refine List.pairwise_cons.mpr ⟨fun D hD ↦ ?_, ih hL.2⟩
    cases L with
    | nil => simp at hD
    | cons E _ =>
      rcases List.mem_cons.mp hD with rfl | hD'
      · exact hL.1 D rfl
      · exact hdisj.reaches_trans (hL.1 E rfl) ((List.pairwise_cons.mp (ih hL.2)).1 D hD')

private lemma count_dropLast_comp [BEq V] {a b c : V}
    (p : Path a b) (q : Path b c) (x : V) :
    (p.comp q).vertices.dropLast.count x =
      p.vertices.dropLast.count x + q.vertices.dropLast.count x := by
  rw [Path.vertices_comp, List.dropLast_append_of_ne_nil q.vertices_ne_nil, List.count_append]

private lemma count_dropLast_loopPow [BEq V] {a : V}
    (c : Path a a) (n : ℕ) (x : V) :
    (c.loopPow n).vertices.dropLast.count x = n * c.vertices.dropLast.count x := by
  induction n with
  | zero => simp
  | succ _ ih => rw [Path.loopPow_succ, count_dropLast_comp, ih, Nat.succ_mul]

private def chainPathPrefix {r : ℕ} {v : Fin r → V} (c : ∀ i, Path (v i) (v i))
    (t : ∀ i : Fin (r - 1), Path (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩))
    (a : Fin r → ℕ) : ∀ (k : ℕ) (hk : k < r), Path (v ⟨0, by omega⟩) (v ⟨k, hk⟩)
  | 0, hk => (c ⟨0, hk⟩).loopPow (a ⟨0, hk⟩)
  | k + 1, hk => ((chainPathPrefix c t a k (by omega)).comp (t ⟨k, by omega⟩)).comp
      ((c ⟨k + 1, hk⟩).loopPow (a ⟨k + 1, hk⟩))

private lemma chainPathPrefix_length_le {r : ℕ} {v : Fin r → V} (c : ∀ i, Path (v i) (v i))
    (t : ∀ i : Fin (r - 1), Path (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩))
    (a : Fin r → ℕ) {m : ℕ} (ha : ∀ i, a i ≤ m) {k : ℕ} (hk : k < r) :
    (chainPathPrefix c t a k hk).length ≤
      (∑ i : Fin r, (c i).length) * m + ∑ i : Fin (r - 1), (t i).length := by
  have heq : ∀ (k : ℕ) (hk : k < r), (chainPathPrefix c t a k hk).length =
      (∑ j : Fin (k + 1), a ⟨j.1, by omega⟩ * (c ⟨j.1, by omega⟩).length) +
      ∑ j : Fin k, (t ⟨j.1, by omega⟩).length := fun k ↦ by
    induction k with
    | zero => intro hk; simp [chainPathPrefix]
    | succ k ih =>
      intro hk; rw [chainPathPrefix, Path.length_comp, Path.length_comp, ih (by omega),
        Path.length_loopPow, Fin.sum_univ_castSucc (n := k + 1)
          (f := fun j : Fin (k + 2) ↦ a ⟨j.1, by omega⟩ * (c ⟨j.1, by omega⟩).length),
        Fin.sum_univ_castSucc (n := k) (f := fun j : Fin (k + 1) ↦ (t ⟨j.1, by omega⟩).length)]
      simp only [Fin.val_castSucc, Fin.val_last]; ring
  rw [heq]
  let embC : Fin (k + 1) ↪ Fin r := ⟨fun j ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let embT : Fin k ↪ Fin (r - 1) := ⟨fun j ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have h1 : (∑ j : Fin (k + 1), a ⟨j.1, by omega⟩ * (c ⟨j.1, by omega⟩).length) ≤
      (∑ i : Fin r, (c i).length) * m := by
    rw [Finset.sum_mul]; change (∑ j : Fin (k + 1), a (embC j) * (c (embC j)).length) ≤ _
    rw [← Finset.sum_map Finset.univ embC (fun i ↦ a i * (c i).length)]
    exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans
      (Finset.sum_le_sum fun i _ ↦ by rw [mul_comm]; exact Nat.mul_le_mul_left _ (ha i))
  have h2 : (∑ j : Fin k, (t ⟨j.1, by omega⟩).length) ≤ ∑ i : Fin (r - 1), (t i).length := by
    change (∑ j : Fin k, (t (embT j)).length) ≤ _
    rw [← Finset.sum_map Finset.univ embT (fun i ↦ (t i).length)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  omega

private lemma chainPathPrefix_injective (hdisj : HasDisjointCycles V) {r : ℕ}
    {C : Fin r → CycleClass V} (hC_inj : Function.Injective C)
    {v : Fin r → V} {c : ∀ i, Path (v i) (v i)} (hc : ∀ i, (c i).IsCycle)
    (hC_eq : ∀ i, C i = CycleClass.mk (c i) (hc i))
    (t : ∀ i : Fin (r - 1), Path (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩))
    {k : ℕ} (hk : k < r) (hk_eq : k + 1 = r) :
    Function.Injective (fun a : Fin r → ℕ ↦ chainPathPrefix c t a k hk) := by
  classical
  have hcnt_eq : ∀ (a : Fin r → ℕ) (x : V) (k : ℕ) (hk : k < r),
      (chainPathPrefix c t a k hk).vertices.dropLast.count x =
        (∑ j : Fin (k + 1), a ⟨j.1, by omega⟩ * (c ⟨j.1, by omega⟩).vertices.dropLast.count x) +
        ∑ j : Fin k, (t ⟨j.1, by omega⟩).vertices.dropLast.count x := fun a x k ↦ by
    induction k with
    | zero => intro hk; simp [chainPathPrefix, count_dropLast_loopPow]
    | succ k ih =>
      intro hk; rw [chainPathPrefix, count_dropLast_comp, count_dropLast_comp, ih (by omega),
        count_dropLast_loopPow, Fin.sum_univ_castSucc (n := k + 1) (f := fun j : Fin (k + 2) ↦
          a ⟨j.1, by omega⟩ * (c ⟨j.1, by omega⟩).vertices.dropLast.count x),
        Fin.sum_univ_castSucc (n := k)
          (f := fun j : Fin (k + 1) ↦ (t ⟨j.1, by omega⟩).vertices.dropLast.count x)]
      simp only [Fin.val_castSucc, Fin.val_last]; ring
  intro a₁ a₂ h; funext i
  have hcnt := congrArg (fun p : Path _ _ ↦ p.vertices.dropLast.count (v i)) h
  rw [hcnt_eq, hcnt_eq] at hcnt
  have hsum : ∀ a : Fin r → ℕ,
      (∑ j : Fin (k + 1),
        a ⟨j.1, by omega⟩ * (c ⟨j.1, by omega⟩).vertices.dropLast.count (v i)) = a i := fun a ↦ by
    rw [Finset.sum_eq_single (⟨i.1, by omega⟩ : Fin (k + 1))]
    · rw [show (⟨i.1, by omega⟩ : Fin r) = i from Fin.ext rfl,
        List.nodup_iff_count_eq_one.mp (hc i).2 (v i) (start_mem_dropLast (hc i).length_pos),
        mul_one]
    · intro j _ hji
      have hne : (⟨j.1, by omega⟩ : Fin r) ≠ i := fun h ↦
        hji (Fin.ext (show j.1 = i.1 from congrArg Fin.val h))
      have h0 : (c ⟨j.1, by omega⟩).vertices.dropLast.count (v i) = 0 :=
        List.count_eq_zero.mpr fun hm ↦ Set.disjoint_left.mp
          (hdisj.disjoint_vertices (fun heq ↦ hne (hC_inj heq)))
          (by rw [hC_eq _, CycleClass.mem_vertices_mk]; exact List.mem_of_mem_dropLast hm)
          (by rw [hC_eq i]; exact CycleClass.base_mem_vertices _ _)
      rw [h0, mul_zero]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  rw [hsum a₁, hsum a₂] at hcnt; exact Nat.add_right_cancel hcnt

private lemma exists_chain_data_at (hdisj : HasDisjointCycles V)
    {L : List (CycleClass V)} (hL : IsCycleChain L) (hr : 0 < L.length)
    {u_last : V} (hu_last : u_last ∈ L[L.length - 1].vertices) :
    ∃ (C : Fin L.length → CycleClass V) (v : Fin L.length → V)
      (c : ∀ i, Path (v i) (v i)) (hc : ∀ i, (c i).IsCycle)
      (_ : ∀ i : Fin (L.length - 1), Path (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩)),
      Function.Injective C ∧ (∀ i, C i = L[i.1]) ∧ (∀ i, C i = CycleClass.mk (c i) (hc i)) ∧
      v ⟨L.length - 1, by omega⟩ = u_last := by
  let C : Fin L.length → CycleClass V := fun i ↦ L[i.1]
  have hpw := pairwise_reaches_of_chain hdisj hL
  have hC_inj : Function.Injective C := fun i j hij ↦ by
    by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ((List.pairwise_iff_getElem.mp hpw) i.1 j.1 i.2 j.2 hlt).1 hij
    · exact ((List.pairwise_iff_getElem.mp hpw) j.1 i.1 j.2 i.2 hgt).1 hij.symm
  let v : Fin L.length → V := fun i ↦
    if _ : i.1 = L.length - 1 then u_last else (C i).vertices_nonempty.some
  have hv_mem : ∀ i, v i ∈ L[i.1].vertices := fun i ↦ by
    dsimp only [v]; split_ifs with h
    · simpa [h] using hu_last
    · exact (C i).vertices_nonempty.some_mem
  choose c hc hC_eq using fun i ↦ CycleClass.exists_rep_at (show v i ∈ (C i).vertices from hv_mem i)
  have htrans : ∀ i : Fin (L.length - 1),
      Nonempty (Path (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩)) := fun i ↦
    (CycleClass.reaches_iff_forall.mp ((List.pairwise_iff_getElem.mp hpw) i.1 (i.1 + 1)
      (by omega) (by omega) (Nat.lt_succ_self _))).2 _
      (hv_mem ⟨i.1, by omega⟩) _ (hv_mem ⟨i.1 + 1, by omega⟩)
  exact ⟨C, v, c, hc, fun i ↦ Classical.choice (htrans i), hC_inj, fun _ ↦ rfl, hC_eq, by simp [v]⟩

private lemma le_gkDim_of_linear_growth {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (W : Submodule k A) [Module.Finite k W] (h1 : (1 : A) ∈ W)
    {d : ℕ} {K₀ K₁ : ℕ} (hK₀ : 1 ≤ K₀)
    (hgrow : ∀ m : ℕ, 1 ≤ m → m ^ d ≤ Module.finrank k ↑(W ^ (K₀ * m + K₁))) :
    ((d : ℕ) : EReal) ≤ Algebra.gkDim k A := by
  have h1W : (1 : Submodule k A) ≤ W := Submodule.one_le.mpr h1
  let B : ℕ := 2 * (K₀ + K₁); let C_low : ℝ := ((B : ℝ) ^ d)⁻¹
  rw [← EReal.coe_natCast]
  refine Algebra.le_gkDim_of_subspace W h1 ⟨C_low, by positivity, fun n _ ↦ ?_⟩
  by_cases hsmall : n < B
  · have hnt : (1 : ℝ) ≤ (Module.finrank k ↑(W ^ n) : ℝ) := by
      have h1m := hgrow 1 le_rfl
      have _ : Nontrivial A := ⟨⟨1, 0, fun h10 ↦ by
        have _ : Subsingleton A := subsingleton_of_zero_eq_one h10.symm
        have _ : Module.Finite k ↑(W ^ (K₀ * 1 + K₁)) := Algebra.finite_pow inferInstance _
        simp [Module.finrank_zero_of_subsingleton] at h1m⟩⟩
      exact_mod_cast Algebra.one_le_finrank_pow inferInstance h1 n
    have hle1 : C_low * (n : ℝ) ^ (d : ℝ) ≤ 1 := by
      rw [Real.rpow_natCast, inv_mul_le_iff₀ (by positivity), mul_one]
      exact pow_le_pow_left₀ (Nat.cast_nonneg n) (Nat.cast_le.mpr hsmall.le) d
    exact hle1.trans hnt
  · push Not at hsmall
    let m : ℕ := (n - K₁) / K₀; have hm_pos : 1 ≤ m := Nat.div_pos (by omega) (by omega)
    have hK_le : K₀ * m + K₁ ≤ n := by have hmd := Nat.mul_div_le (n - K₁) K₀; dsimp only [m]; omega
    have _ : Module.Finite k ↑(W ^ n) := Algebra.finite_pow inferInstance n
    have hfr := (hgrow m hm_pos).trans (Submodule.finrank_mono (pow_le_pow_right' h1W hK_le))
    have hn_le : n ≤ B * m := by
      have hlt : n - K₁ < K₀ * (m + 1) := Nat.lt_mul_div_succ (n - K₁) (by omega)
      have : n - K₁ ≤ 2 * K₀ * m := by
        have := Nat.mul_le_mul_left K₀ (show m + 1 ≤ 2 * m by omega); linarith
      have : K₁ ≤ 2 * K₁ * m := by
        have := Nat.mul_le_mul_left K₁ (show 1 ≤ 2 * m by omega); linarith
      have : B * m = 2 * K₀ * m + 2 * K₁ * m := by dsimp only [B]; ring
      omega
    have hpow : C_low * (n : ℝ) ^ (d : ℝ) ≤ (m : ℝ) ^ d := by
      rw [Real.rpow_natCast, inv_mul_le_iff₀ (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hn_le) d
    exact hpow.trans (by exact_mod_cast hfr)

private lemma le_gkDim_of_monomial_family {k : Type w} [Field k] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] (spec : ∀ u : V, IsRegularVertex u → Star u)
    {d : ℕ} (K₀ K₁ : ℕ) (hK₀ : 1 ≤ K₀) (ι : ℕ → Type*) [∀ m, Fintype (ι m)]
    (hcard_eq : ∀ m, 1 ≤ m → Fintype.card (ι m) = m ^ d) {u v w : V}
    (P : ∀ m, ι m → Path u w) (Q : ∀ m, ι m → Path v w)
    (hinj : ∀ m, Function.Injective (fun i ↦ (P m i, Q m i)))
    (hnod : ∀ m i, IsNodPath spec (monomialDPath (P m i) (Q m i)))
    (hlen : ∀ m, 1 ≤ m → ∀ i, max 1 ((P m i).length + (Q m i).length) ≤ K₀ * m + K₁) :
    ((d : ℕ) : EReal) ≤ Algebra.gkDim k (LeavittPathAlgebra k V) := by
  have _ := finite_generatorSubspace (k := k) (V := V)
  refine le_gkDim_of_linear_growth (generatorSubspace k V) (one_mem_generatorSubspace k)
    (d := d) (K₀ := K₀) (K₁ := K₁) hK₀ fun m hm ↦ ?_
  have _ : Module.Finite k ↑(generatorSubspace k V ^ (K₀ * m + K₁)) :=
    Algebra.finite_pow inferInstance _
  rw [← hcard_eq m hm]
  exact ((linearIndependent_monomials (k := k) spec (P m) (Q m) (hinj m) (hnod m)).codRestrict
    (generatorSubspace k V ^ (K₀ * m + K₁))
    fun i ↦ normalFormMonomial_mem_gen_pow k (P m i) (Q m i) (hlen m hm i)).fintype_card_le_finrank

/-- **Lower bound along a maximal cycle chain**: if `V` is a finite quiver with disjoint cycles
and `1 ≤ maxCycleChainLength V`, then `2 * maxCycleChainLength V - 1 ≤ gkDim k (L_k(V))`. -/
theorem two_mul_maxCycleChainLength_sub_one_le_gkDim (k : Type w) [Field k] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] (hdisj : HasDisjointCycles V) (hd : 1 ≤ maxCycleChainLength V) :
    ((2 * maxCycleChainLength V - 1 : ℕ) : EReal) ≤ Algebra.gkDim k (LeavittPathAlgebra k V) := by
  classical
  obtain ⟨L, hL, hlen⟩ := hdisj.exists_isCycleChain_length_eq
  have hr : 1 ≤ L.length := hlen.symm ▸ hd
  let spec := defaultSpecialEdge (unitWeight V); rw [← hlen]
  by_cases hr1 : L.length = 1
  · obtain ⟨u, hu⟩ := L[0].vertices_nonempty; obtain ⟨c, hc, _⟩ := CycleClass.exists_rep_at hu
    rw [show 2 * L.length - 1 = 1 by omega]
    exact le_gkDim_of_monomial_family (k := k) spec c.length 1 hc.length_pos (fun m ↦ Fin m)
      (fun _ _ ↦ by simp) (fun m f ↦ c.loopPow (f.1 + 1)) (fun _ _ ↦ Path.nil)
      (fun _ _ _ h ↦
        Fin.ext (Nat.succ.inj (Path.loopPow_injective hc.length_pos (congrArg Prod.fst h))))
      (fun _ _ ↦ isNodPath_monomial_nil spec _) fun m hm f ↦ by
        rw [Path.length_nil, add_zero, Path.length_loopPow]
        have : (f.1 + 1) * c.length ≤ c.length * m := by
          rw [mul_comm c.length m]; exact Nat.mul_le_mul_right _ f.2
        have : 1 ≤ c.length * m := Nat.mul_pos hc.length_pos hm; exact max_le (by omega) (by omega)
  · obtain ⟨r', hr'⟩ : ∃ r' : ℕ, L.length = r' + 2 := ⟨L.length - 2, by omega⟩
    have hpw := pairwise_reaches_of_chain hdisj hL
    have hreach_last : L[r'].Reaches L[r' + 1] :=
      (List.pairwise_iff_getElem.mp hpw) r' (r' + 1) (by omega) (by omega) (Nat.lt_succ_self _)
    obtain ⟨u_prev, hu_prev, u_hit, hu_hit, ⟨p_raw⟩⟩ := hreach_last.2
    obtain ⟨u_last, p_first, _, _, hu_last, hp_first_av⟩ :=
      exists_first_mem_split p_raw ⟨u_hit, Path.end_mem_vertices p_raw, hu_hit⟩
    have hp_first_pos : 0 < p_first.length := Nat.pos_of_ne_zero fun h0 ↦
      Set.disjoint_left.mp (hdisj.disjoint_vertices hreach_last.1) hu_prev
        (Path.eq_of_length_zero p_first h0 ▸ hu_last)
    obtain ⟨x_in, p_in, e_in, hp_first_eq⟩ :=
      (Path.length_ne_zero_iff_eq_cons p_first).mp hp_first_pos.ne'
    have hx_in_not : x_in ∉ L[r' + 1].vertices := hp_first_av x_in <| by
      rw [hp_first_eq, Path.vertices_cons, List.concat_eq_append, List.dropLast_concat]
      exact Path.end_mem_vertices p_in
    obtain ⟨C, v, c, hc, t₀, hC_inj, hC_get, hC_eq, hv_last⟩ :=
      exists_chain_data_at hdisj hL (by omega) (by simpa [hr'] using hu_last)
    have hv_prev_mem : v ⟨r', by omega⟩ ∈ L[r'].vertices := by
      rw [← hC_get ⟨r', by omega⟩, hC_eq]; exact CycleClass.base_mem_vertices _ _
    obtain ⟨q_prev⟩ := L[r'].reachable_of_mem_vertices hv_prev_mem hu_prev
    have hv_end : v ⟨r' + 1, by omega⟩ = u_last := by
      have hidx : (⟨r' + 1, by omega⟩ : Fin L.length) = ⟨L.length - 1, by omega⟩ :=
        Fin.ext (show r' + 1 = L.length - 1 by omega)
      rw [hidx, hv_last]
    let e_in' : x_in ⟶ v ⟨r' + 1, by omega⟩ := hv_end.symm ▸ e_in
    let t : ∀ i : Fin (L.length - 1), Path (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩) := fun i ↦
      if hi : i.1 = r' then ((q_prev.comp p_in).cons e_in').cast (congrArg v (Fin.ext hi.symm))
        (congrArg v (Fin.ext (congrArg (· + 1) hi.symm)))
      else t₀ i
    have ht_last : t ⟨r', by omega⟩ = (q_prev.comp p_in).cons e_in' := by simp [t]
    obtain ⟨x_cyc, c_pre, e_cyc, hc_last_eq⟩ :=
      (Path.length_ne_zero_iff_eq_cons (c ⟨r' + 1, by omega⟩)).mp
        (hc ⟨r' + 1, by omega⟩).length_pos.ne'
    have hx_cyc_mem : x_cyc ∈ L[r' + 1].vertices := by
      rw [← hC_get ⟨r' + 1, by omega⟩, hC_eq, CycleClass.mem_vertices_mk, hc_last_eq,
        Path.mem_vertices_cons]
      exact Or.inl (Path.end_mem_vertices c_pre)
    have harrows_ne : (⟨x_cyc, v ⟨r' + 1, by omega⟩, e_cyc⟩ : Quiver.Total V) ≠
        ⟨x_in, v ⟨r' + 1, by omega⟩, e_in'⟩ := fun heq ↦
      hx_in_not ((Quiver.Total.mk.inj heq).1 ▸ hx_cyc_mem)
    let S_c := ∑ i : Fin L.length, (c i).length
    let S_t := ∑ i : Fin (L.length - 1), (t i).length
    let mkA {m : ℕ} : (Fin L.length → Fin m) → (Fin L.length → ℕ) := fun f i ↦ (f i).1 + 1
    let mkB {m : ℕ} : (Fin (L.length - 1) → Fin m) → (Fin L.length → ℕ) := fun g i ↦
      if h : i.1 < L.length - 1 then (g ⟨i.1, h⟩).1 + 1 else 0
    refine le_gkDim_of_monomial_family (k := k) spec (max 1 (2 * S_c)) (2 * S_t + 1)
      (le_max_left 1 _) (fun m ↦ (Fin L.length → Fin m) × (Fin (L.length - 1) → Fin m))
      (fun m _ ↦ by simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
                    congr 1; omega)
      (fun _ fg ↦ chainPathPrefix c t (mkA fg.1) (r' + 1) (by omega))
      (fun _ fg ↦ chainPathPrefix c t (mkB fg.2) (r' + 1) (by omega))
      (fun m fg₁ fg₂ h ↦ by
        rcases fg₁ with ⟨f₁, g₁⟩; rcases fg₂ with ⟨f₂, g₂⟩
        have hP := chainPathPrefix_injective hdisj hC_inj hc hC_eq t (k := r' + 1) (by omega)
          (by omega) (congrArg Prod.fst h)
        have hQ := chainPathPrefix_injective hdisj hC_inj hc hC_eq t (k := r' + 1) (by omega)
          (by omega) (congrArg Prod.snd h)
        refine Prod.ext (funext fun i ↦ Fin.ext (Nat.succ.inj (congrFun hP i)))
          (funext fun i ↦ Fin.ext ?_)
        have hi := congrFun hQ ⟨i.1, by omega⟩
        change mkB g₁ ⟨i.1, by omega⟩ = mkB g₂ ⟨i.1, by omega⟩ at hi
        simp only [mkB, i.2, ↓reduceDIte] at hi; exact Nat.succ.inj hi)
      (fun m fg ↦ by
        rcases fg with ⟨f, g⟩
        have hP_eq : chainPathPrefix c t (mkA f) (r' + 1) (by omega) =
            (((chainPathPrefix c t (mkA f) r' (by omega)).comp (t ⟨r', by omega⟩)).comp
              (((c ⟨r' + 1, by omega⟩).loopPow
                (f ⟨r' + 1, by omega⟩).1).comp c_pre)).cons e_cyc := by
          dsimp only [chainPathPrefix, mkA]
          rw [Path.loopPow_succ, hc_last_eq, Path.comp_cons, Path.comp_cons]
        have hQ_eq : chainPathPrefix c t (mkB g) (r' + 1) (by omega) =
            ((chainPathPrefix c t (mkB g) r' (by omega)).comp (q_prev.comp p_in)).cons e_in' := by
          dsimp only [chainPathPrefix]
          have h0 : mkB g ⟨r' + 1, by omega⟩ = 0 := by dsimp only [mkB]; split_ifs with h <;> omega
          rw [h0, Path.loopPow_zero, Path.comp_nil, ht_last, Path.comp_cons]
        rw [hP_eq, hQ_eq]; exact isNodPath_monomial_cons_ne spec _ e_cyc _ e_in' harrows_ne)
      (fun m hm fg ↦ by
        rcases fg with ⟨f, g⟩; dsimp only
        have hP_len := chainPathPrefix_length_le c t (mkA f) (fun i ↦ (f i).2) (k := r' + 1)
          (by omega)
        have hQ_len := chainPathPrefix_length_le c t (mkB g) (fun i ↦ by
          dsimp only [mkB]; split_ifs with h; exacts [(g ⟨i.1, h⟩).2, Nat.zero_le m])
          (k := r' + 1) (by omega)
        change _ ≤ S_c * m + S_t at hP_len hQ_len
        have hmul : 2 * (S_c * m) ≤ max 1 (2 * S_c) * m := by
          rw [← mul_assoc]; exact Nat.mul_le_mul_right m (le_max_right _ _)
        exact max_le (by have := Nat.mul_pos (le_max_left 1 (2 * S_c)) hm; omega) (by omega))

/-- **Lower bound along a maximal exit cycle chain**: if `V` is a finite quiver with disjoint
cycles and `1 ≤ maxExitCycleChainLength V`, then
`2 * maxExitCycleChainLength V ≤ gkDim k (L_k(V))`. -/
theorem two_mul_maxExitCycleChainLength_le_gkDim (k : Type w) [Field k] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] (hdisj : HasDisjointCycles V)
    (hd : 1 ≤ maxExitCycleChainLength V) :
    ((2 * maxExitCycleChainLength V : ℕ) : EReal) ≤ Algebra.gkDim k (LeavittPathAlgebra k V) := by
  classical
  obtain ⟨L, hL, hlen⟩ := hdisj.exists_isExitCycleChain_length_eq
  have hr : 1 ≤ L.length := hlen.symm ▸ hd
  have hlast_exit : L[L.length - 1].HasExit := hL.2 L[L.length - 1] <| by
    have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq,
      List.getLast_eq_getElem]
  obtain ⟨u_ex, hu_ex, z_ex, hz_ex, ⟨e_ex⟩⟩ := hdisj.exists_hom_notMem_of_hasExit hlast_exit
  obtain ⟨C, v, c, hc, t, hC_inj, hC_get, hC_eq, hv_last⟩ :=
    exists_chain_data_at hdisj hL.1 (by omega) hu_ex
  obtain ⟨y_cyc, e_cyc, q_cyc, hc_first⟩ :=
    firstArrow_pos (c ⟨L.length - 1, by omega⟩) (hc ⟨L.length - 1, by omega⟩).length_pos
  have hy_cyc_mem : y_cyc ∈ L[L.length - 1].vertices := by
    rw [← hC_get ⟨L.length - 1, by omega⟩, hC_eq, CycleClass.mem_vertices_mk, ← hc_first,
      Path.vertices_comp, List.mem_append]; exact Or.inr (Path.start_mem_vertices q_cyc)
  let e_ex' : v ⟨L.length - 1, by omega⟩ ⟶ z_ex := hv_last.symm ▸ e_ex
  let spec : ∀ u : V, IsRegularVertex u → Star u := fun u hu ↦
    if h : u = v ⟨L.length - 1, by omega⟩ then
      h ▸ (⟨y_cyc, e_cyc⟩ : Star (v ⟨L.length - 1, by omega⟩))
    else defaultSpecialEdge (unitWeight V) u hu
  have hspec_ne : ∀ hx : IsRegularVertex (v ⟨L.length - 1, by omega⟩),
      (⟨z_ex, e_ex'⟩ : Star (v ⟨L.length - 1, by omega⟩)) ≠ spec (v ⟨L.length - 1, by omega⟩) hx :=
    fun _ ↦ by simpa [spec] using (fun heq ↦ hz_ex ((Sigma.mk.inj heq).1 ▸ hy_cyc_mem) :
      (⟨z_ex, e_ex'⟩ : Star (v ⟨L.length - 1, by omega⟩)) ≠ ⟨y_cyc, e_cyc⟩)
  let S_c := ∑ i : Fin L.length, (c i).length
  let S_t := ∑ i : Fin (L.length - 1), (t i).length
  let mkA {m : ℕ} : (Fin L.length → Fin m) → (Fin L.length → ℕ) := fun f i ↦ (f i).1 + 1
  rw [← hlen]
  refine le_gkDim_of_monomial_family (k := k) spec (max 1 (2 * S_c)) (2 * S_t + 3)
    (le_max_left 1 _) (fun m ↦ (Fin L.length → Fin m) × (Fin L.length → Fin m))
    (fun m _ ↦ by simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add,
                    two_mul])
    (fun _ fg ↦ (chainPathPrefix c t (mkA fg.1) (L.length - 1) (by omega)).cons e_ex')
    (fun _ fg ↦ (chainPathPrefix c t (mkA fg.2) (L.length - 1) (by omega)).cons e_ex')
    (fun m fg₁ fg₂ h ↦ by
      rcases fg₁ with ⟨f₁, g₁⟩; rcases fg₂ with ⟨f₂, g₂⟩
      have hP := chainPathPrefix_injective hdisj hC_inj hc hC_eq t (k := L.length - 1) (by omega)
        (by omega) (eq_of_heq (Path.heq_of_cons_eq_cons (congrArg Prod.fst h)))
      have hQ := chainPathPrefix_injective hdisj hC_inj hc hC_eq t (k := L.length - 1) (by omega)
        (by omega) (eq_of_heq (Path.heq_of_cons_eq_cons (congrArg Prod.snd h)))
      exact Prod.ext (funext fun i ↦ Fin.ext (Nat.succ.inj (congrFun hP i)))
        (funext fun i ↦ Fin.ext (Nat.succ.inj (congrFun hQ i))))
    (fun _ _ ↦ isNodPath_monomial_cons_ne_spec spec _ _ e_ex' hspec_ne)
    (fun m hm fg ↦ by
      rcases fg with ⟨f, g⟩; dsimp only [Path.length_cons]
      have hP_le := chainPathPrefix_length_le c t (mkA f) (fun i ↦ (f i).2) (k := L.length - 1)
        (by omega)
      have hQ_le := chainPathPrefix_length_le c t (mkA g) (fun i ↦ (g i).2) (k := L.length - 1)
        (by omega)
      change _ ≤ S_c * m + S_t at hP_le hQ_le
      have hmul : 2 * (S_c * m) ≤ max 1 (2 * S_c) * m := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right m (le_max_right _ _)
      exact max_le (by have := Nat.mul_pos (le_max_left 1 (2 * S_c)) hm; omega) (by omega))
end PolynomialLowerBounds

/-! ### 4. Main Alahmadi–Alsuhami–Jain–Zelmanov theorems and concrete witnesses -/

section MainTheorems
variable {V : Type u} [Quiver.{v} V]

/-- **Alahmadi–Alsuhami–Jain–Zelmanov GK-dimension formula**: for any field `k` and finite quiver
`V` with disjoint cycles, `Algebra.gkDim k (LeavittPathAlgebra k V)` equals
`max (2 * maxCycleChainLength V - 1) (2 * maxExitCycleChainLength V)`. -/
theorem gkDim_eq_of_hasDisjointCycles (k : Type w) [Field k] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] (hdisj : HasDisjointCycles V) :
    Algebra.gkDim k (LeavittPathAlgebra k V) =
      (((max (2 * (maxCycleChainLength V : ℤ) - 1) (2 * (maxExitCycleChainLength V : ℤ)) : ℤ) :
        ℝ) : EReal) := by
  refine le_antisymm (gkDim_le_of_hasDisjointCycles k hdisj) ?_
  set d₁ := maxCycleChainLength V; set d₂ := maxExitCycleChainLength V
  rcases Nat.eq_zero_or_pos d₁ with hd₁ | hd₁
  · have hacyc : TauCeti.Quiver.IsAcyclic V := by
      rw [TauCeti.Quiver.isAcyclic_def]; intro a p; by_contra hne
      obtain ⟨_, _, c, _, hc, _⟩ := exists_isCycle_subpath_of_closed p
        (Nat.pos_of_ne_zero fun hl ↦ hne (p.eq_nil_of_length_zero hl))
      have h1 := hdisj.length_le_maxCycleChainLength (List.isChain_singleton (CycleClass.mk c hc))
      simp only [List.length_singleton] at h1; omega
    have _ : Module.Finite k (LeavittPathAlgebra k V) := moduleFinite_of_isAcyclic k hacyc
    have hd₂ : d₂ = 0 := Nat.eq_zero_of_le_zero
      (hd₁ ▸ hdisj.maxExitCycleChainLength_le_maxCycleChainLength)
    rw [Algebra.gkDim_eq_zero_of_finite, hd₁, hd₂]; norm_num
  · have h1 := two_mul_maxCycleChainLength_sub_one_le_gkDim k hdisj hd₁
    rcases le_total (2 * (d₁ : ℤ) - 1) (2 * (d₂ : ℤ)) with hle | hle
    · rw [max_eq_right hle]
      exact (two_mul_maxExitCycleChainLength_le_gkDim k hdisj (by omega)).trans_eq' (by norm_cast)
    · have hz : ((2 * d₁ - 1 : ℕ) : ℤ) = 2 * (d₁ : ℤ) - 1 := by omega
      rw [max_eq_left hle, ← hz]; exact h1.trans_eq' (by norm_cast)

/-- **Alahmadi–Alsuhami–Jain–Zelmanov sink-chain formula**: for any field `k` and finite quiver
`V` with disjoint cycles, `gkDim k (L_k(V))` equals `2 * maxCycleChainLength V` if
`maxCycleChainLength V = maxSinkCycleChainLength V` and `2 * maxCycleChainLength V - 1`
otherwise. -/
theorem gkDim_eq_ite_of_hasDisjointCycles (k : Type w) [Field k] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] (hdisj : HasDisjointCycles V) :
    Algebra.gkDim k (LeavittPathAlgebra k V) =
      if maxCycleChainLength V = maxSinkCycleChainLength V then
        ((2 * maxCycleChainLength V : ℕ) : EReal)
      else ((2 * maxCycleChainLength V - 1 : ℕ) : EReal) := by
  rw [gkDim_eq_of_hasDisjointCycles k hdisj, hdisj.max_two_mul_cycleChain_eq_ite]
  split_ifs with h
  · norm_cast
  · have hd₁ : 1 ≤ maxCycleChainLength V := by
      by_contra hlt; have h0 : maxCycleChainLength V = 0 := by omega
      have hs0 := Nat.eq_zero_of_le_zero
        ((hdisj.maxSinkCycleChainLength_le_maxExitCycleChainLength.trans
          hdisj.maxExitCycleChainLength_le_maxCycleChainLength).trans h0.le)
      exact h (h0.trans hs0.symm)
    have hz : ((2 * maxCycleChainLength V - 1 : ℕ) : ℤ) =
        2 * (maxCycleChainLength V : ℤ) - 1 := by omega
    rw [← hz]; norm_cast

/-- **Alahmadi–Alsuhami–Jain–Zelmanov finite-GK-dimension characterization**: for any field `k`
and finite quiver `V`, `LeavittPathAlgebra k V` has finite Gelfand–Kirillov dimension if and only
if `V` has disjoint cycles. -/
theorem gkDim_lt_top_iff_hasDisjointCycles (k : Type w) [Field k] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] :
    Algebra.gkDim k (LeavittPathAlgebra k V) < ⊤ ↔ HasDisjointCycles V := by
  refine ⟨fun hlt ↦ ?_, fun hdisj ↦ ?_⟩
  · by_contra hnot; rw [gkDim_eq_top_of_not_hasDisjointCycles k hnot] at hlt; exact lt_irrefl _ hlt
  · rw [gkDim_eq_of_hasDisjointCycles k hdisj]; exact EReal.coe_lt_top _
end MainTheorems

/-! ### 5. Concrete `ℚ`-algebra witnesses -/

section ConcreteWitnesses
/-- Acyclic witness: `LeavittPathAlgebra ℚ OrientedA2` has Gelfand–Kirillov dimension `0`. -/
theorem gkDim_rat_orientedA2 : Algebra.gkDim ℚ (LeavittPathAlgebra ℚ OrientedA2) = 0 := by
  rw [Algebra.gkDim_congr (orientedA2AlgEquiv ℚ)]
  exact Algebra.gkDim_eq_zero_of_finite ℚ (Matrix (Fin 2) (Fin 2) ℚ)

/-- Disjoint-cycles witness: `LeavittPathAlgebra ℚ DisjointTwoLoopsQuiver` has Gelfand–Kirillov
dimension `1`. -/
theorem gkDim_rat_disjointTwoLoopsQuiver :
    Algebra.gkDim ℚ (LeavittPathAlgebra ℚ DisjointTwoLoopsQuiver) = 1 := by
  have hdisj := hasDisjointCycles_disjointTwoLoopsQuiver
  have hmulti := isMultiHeadedComet_disjointTwoLoopsQuiver
  have hle1 := (hdisj.maxCycleChainLength_le_one_iff_isMultiHeadedComet hmulti.2.1).mpr hmulti
  have hne0 : maxCycleChainLength DisjointTwoLoopsQuiver ≠ 0 := fun h0 ↦
    ((hdisj.maxCycleChainLength_eq_zero_iff_isEmpty hmulti.2.1).mp h0).elim
      (false : DisjointTwoLoopsQuiver)
  have hd₁ : maxCycleChainLength DisjointTwoLoopsQuiver = 1 := by omega
  have hd₂ : maxExitCycleChainLength DisjointTwoLoopsQuiver = 0 := by
    obtain ⟨L, hL, hlen⟩ := hdisj.exists_isExitCycleChain_length_eq
    cases L with
    | nil => exact hlen.symm
    | cons C L' =>
      have hne : C :: L' ≠ [] := List.cons_ne_nil C L'
      exact False.elim (not_hasExit_disjointTwoLoopsQuiver ((C :: L').getLast hne)
        (hL.2 _ (by rw [List.getLast?_eq_some_getLast hne]; rfl)))
  rw [gkDim_eq_of_hasDisjointCycles ℚ hdisj, hd₁, hd₂]; norm_num

/-- Non-disjoint-cycles witness: `LeavittPathAlgebra ℚ CompleteTwoQuiver` has infinite
Gelfand–Kirillov dimension `⊤`. -/
theorem gkDim_rat_completeTwoQuiver :
    Algebra.gkDim ℚ (LeavittPathAlgebra ℚ CompleteTwoQuiver) = ⊤ :=
  gkDim_eq_top_of_not_hasDisjointCycles ℚ not_hasDisjointCycles_completeTwoQuiver
end ConcreteWitnesses

end Quiver.LeavittPathAlgebra
