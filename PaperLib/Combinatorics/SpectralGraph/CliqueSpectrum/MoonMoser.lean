module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moon–Moser Clique-Ratio Monotonicity and Multi-Step Clique Supersaturation

Formalizes vertex-incident clique counts, clique-extension degrees, the Moon–Moser /
Khadžiivanov–Nikiforov clique-ratio monotonicity theorem, and the Bollobás–Nikiforov multi-step
clique supersaturation theorem:

1. **Incident cliques & common-neighbor extensions**: `PaperLib.SimpleGraph.incidentCliqueFinset`,
   `PaperLib.SimpleGraph.incidentCliqueCount` ($k_s(G, u)$),
   `PaperLib.SimpleGraph.cliqueExtFinset`, and `PaperLib.SimpleGraph.cliqueExtCount` ($d_G(C)$),
   with exact double-counting identities $\sum_u k_s(G, u) = s\,k_s(G)$ and
   $\sum_{C \in \mathcal{K}_s(G)} d_G(C) = (s + 1) k_{s+1}(G)$.
2. **Moon–Moser / Khadžiivanov–Nikiforov monotonicity**: for $1 \le s \le t$ with $k_t(G) > 0$
   (in particular $1 \le s \le t < \omega(G)$),
   $\frac{(s + 1) k_{s+1}(G)}{s k_s(G)} - \frac{n}{s} \le
   \frac{(t + 1) k_{t+1}(G)}{t k_t(G)} - \frac{n}{t}$.
3. **Multi-step clique supersaturation**: for $1 \le s \le r < \omega(G)$ and $\alpha \ge 0$,
   $(s + 1) k_{s+1}(G) \ge n^{s+1} \prod_{t=1}^s (\frac{r - t}{r t} + \alpha)$ implies
   $k_{r+1}(G) \ge \alpha \frac{r^2}{r + 1} (\frac{n}{r})^{r+1}$.

## Main definitions

* `PaperLib.SimpleGraph.incidentCliqueFinset`, `PaperLib.SimpleGraph.incidentCliqueCount`,
  `PaperLib.SimpleGraph.cliqueExtFinset`, `PaperLib.SimpleGraph.cliqueExtCount`.

## Main results

* `PaperLib.SimpleGraph.incidentCliqueFinset_def`, `PaperLib.SimpleGraph.incidentCliqueCount_def`,
  `PaperLib.SimpleGraph.mem_incidentCliqueFinset_iff`,
  `PaperLib.SimpleGraph.incidentCliqueCount_one`, `PaperLib.SimpleGraph.card_cliqueFinset_one`,
  `PaperLib.SimpleGraph.card_cliqueFinset_two`, `PaperLib.SimpleGraph.incidentCliqueCount_two`,
  `PaperLib.SimpleGraph.sum_incidentCliqueCount`.
* `PaperLib.SimpleGraph.cliqueExtCount_def`, `PaperLib.SimpleGraph.mem_cliqueExtFinset_iff`,
  `PaperLib.SimpleGraph.sum_cliqueExtCount`, `PaperLib.SimpleGraph.card_cliqueFinset_pos_of_le`.
* `PaperLib.SimpleGraph.moon_moser_clique_step`, `PaperLib.SimpleGraph.moon_moser_clique_mono`,
  `PaperLib.SimpleGraph.moon_moser_clique_mono_of_lt_cliqueNum`.
* `PaperLib.SimpleGraph.prod_turan_step_zero`,
  `PaperLib.SimpleGraph.clique_supersat_of_clique_lower`.

## References

* Béla Bollobás and Vladimir Nikiforov, *Cliques and the spectral radius*, Journal of
  Combinatorial Theory Series B (2007). DOI: 10.1016/j.jctb.2006.12.002.
* László Lovász, *Combinatorial Problems and Exercises*, Elsevier (1993), Problem 11.8.
  DOI: 10.1016/c2009-0-09109-0.
* Béla Bollobás and Vladimir Nikiforov, *Joints in graphs*, Discrete Mathematics (2007).
  DOI: 10.1016/j.disc.2007.03.045.
* Béla Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer (1998),
  Chapter VI, Section 1. DOI: 10.1007/978-1-4612-0619-4.
-/

public section

open Finset _root_.SimpleGraph
open scoped BigOperators

namespace PaperLib.SimpleGraph

/-! ### 1. Vertex-Incident Cliques and Common-Neighbor Clique Extensions -/

section IncidentCliques

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Finset of $s$-cliques of $G$ containing the vertex $u$. -/
@[expose] def incidentCliqueFinset (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) (u : V) :
    Finset (Finset V) :=
  (G.cliqueFinset s).filter (u ∈ ·)

/-- Number $k_s(G, u)$ of $s$-cliques of $G$ containing the vertex $u$. -/
@[expose] def incidentCliqueCount (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) (u : V) : ℕ :=
  #(incidentCliqueFinset G s u)

/-- Definitional unfolding of `PaperLib.SimpleGraph.incidentCliqueFinset`. -/
theorem incidentCliqueFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) (u : V) :
    incidentCliqueFinset G s u = (G.cliqueFinset s).filter (u ∈ ·) :=
  rfl

/-- Definitional unfolding of `PaperLib.SimpleGraph.incidentCliqueCount`. -/
theorem incidentCliqueCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) (u : V) :
    incidentCliqueCount G s u = #((G.cliqueFinset s).filter (u ∈ ·)) :=
  rfl

@[simp]
theorem mem_incidentCliqueFinset_iff {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} {u : V}
    {C : Finset V} :
    C ∈ incidentCliqueFinset G s u ↔ G.IsNClique s C ∧ u ∈ C := by
  simp [incidentCliqueFinset]

/-- Every vertex belongs to a unique $1$-clique $\{u\}$, so $k_1(G, u) = 1$. -/
@[simp]
theorem incidentCliqueCount_one (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    incidentCliqueCount G 1 u = 1 := by
  have heq : incidentCliqueFinset G 1 u = {{u}} := by
    ext C
    simp only [mem_incidentCliqueFinset_iff, isNClique_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hcard⟩, huC⟩
      rcases Finset.card_eq_one.mp hcard with ⟨w, rfl⟩
      rw [Finset.mem_singleton.mp huC]
    · rintro rfl; simp
  rw [incidentCliqueCount, heq, Finset.card_singleton]

/-- Every finite simple graph has $k_1(G) = |V|$ singleton cliques. -/
@[simp]
theorem card_cliqueFinset_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(G.cliqueFinset 1) = Fintype.card V := by
  refine Finset.card_bij (fun C _ ↦ C.choose (fun _ ↦ True) ?_)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (G.mem_cliqueFinset_iff.mp ‹_›).2
    exact ⟨w, by simp⟩
  · intro C₁ h₁ C₂ h₂ heq
    obtain ⟨w₁, rfl⟩ := Finset.card_eq_one.mp (G.mem_cliqueFinset_iff.mp h₁).2
    obtain ⟨w₂, rfl⟩ := Finset.card_eq_one.mp (G.mem_cliqueFinset_iff.mp h₂).2
    have hm1 : ({w₁} : Finset V).choose (fun _ ↦ True) ⟨w₁, by simp⟩ ∈ ({w₁} : Finset V) :=
      (Finset.choose_spec (fun _ ↦ True) ({w₁} : Finset V) ⟨w₁, by simp⟩).1
    have hm2 : ({w₂} : Finset V).choose (fun _ ↦ True) ⟨w₂, by simp⟩ ∈ ({w₂} : Finset V) :=
      (Finset.choose_spec (fun _ ↦ True) ({w₂} : Finset V) ⟨w₂, by simp⟩).1
    rw [Finset.mem_singleton.mp hm1, Finset.mem_singleton.mp hm2] at heq
    rw [heq]
  · intro u _
    refine ⟨{u}, G.mem_cliqueFinset_iff.mpr (by simp [isNClique_iff]), ?_⟩
    have hm : ({u} : Finset V).choose (fun _ ↦ True) ⟨u, by simp⟩ ∈ ({u} : Finset V) :=
      (Finset.choose_spec (fun _ ↦ True) ({u} : Finset V) ⟨u, by simp⟩).1
    exact Finset.mem_singleton.mp hm

/-- Every finite simple graph has $k_2(G) = |E(G)|$ cliques of size $2$. -/
@[simp]
theorem card_cliqueFinset_two (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(G.cliqueFinset 2) = #G.edgeFinset := by
  refine Finset.card_bij
    (fun e _ ↦ Sym2.lift ⟨fun u v ↦ {u, v}, fun u v ↦ by simp [Finset.pair_comm]⟩ e)
    ?_ ?_ ?_ |>.symm
  · intro e he
    induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    rw [G.mem_cliqueFinset_iff, isNClique_iff]
    refine ⟨?_, Finset.card_pair hadj.ne⟩
    change G.IsClique (({u, v} : Finset V) : Set V)
    rw [Finset.coe_pair]
    exact _root_.SimpleGraph.isClique_pair.mpr fun _ ↦ hadj
  · intro e₁ _ e₂ _ heq
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    simp only [Sym2.lift_mk] at heq
    have hu1 : u₁ ∈ ({u₂, v₂} : Finset V) := heq ▸ Finset.mem_insert_self u₁ {v₁}
    have hv1 : v₁ ∈ ({u₂, v₂} : Finset V) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
    have hu2 : u₂ ∈ ({u₁, v₁} : Finset V) := heq.symm ▸ Finset.mem_insert_self u₂ {v₂}
    have hv2 : v₂ ∈ ({u₁, v₁} : Finset V) :=
      heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hv1 hu2 hv2
    rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
    · rcases hu2 with _ | _ <;> rcases hv2 with _ | _ <;> simp_all
    · rfl
    · exact Sym2.eq_swap
    · rcases hu2 with _ | _ <;> rcases hv2 with _ | _ <;> simp_all
  · intro C hC
    rcases (G.mem_cliqueFinset_iff.mp hC) with ⟨hcl, hcard⟩
    rcases Finset.card_eq_two.mp hcard with ⟨u, v, huv, rfl⟩
    have hadj : G.Adj u v := hcl (by simp) (by simp) huv
    exact ⟨s(u, v), G.mem_edgeFinset.mpr hadj, rfl⟩

/-- At $s = 2$, $k_2(G, u) = d_G(u)$ for every vertex $u \in V$. -/
@[simp]
theorem incidentCliqueCount_two (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    incidentCliqueCount G 2 u = G.degree u := by
  rw [← G.card_neighborFinset_eq_degree, incidentCliqueCount]
  refine Finset.card_bij (fun v _ ↦ {u, v}) ?_ ?_ ?_ |>.symm
  · intro v hv
    have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
    rw [mem_incidentCliqueFinset_iff, isNClique_iff]
    refine ⟨⟨?_, Finset.card_pair hadj.ne⟩, Finset.mem_insert_self u {v}⟩
    rw [_root_.SimpleGraph.isClique_iff]
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hadj
    · exact hadj.symm
    · exact (hab rfl).elim
  · intro v₁ hv₁ v₂ hv₂ heq
    have hne1 : u ≠ v₁ := ((G.mem_neighborFinset u v₁).mp hv₁).ne
    have hm : v₁ ∈ ({u, v₂} : Finset V) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
    rcases Finset.mem_insert.mp hm with rfl | hv12
    · exact (hne1 rfl).elim
    · exact Finset.mem_singleton.mp hv12
  · intro C hC
    rcases mem_incidentCliqueFinset_iff.mp hC with ⟨⟨hcl, hcard⟩, huC⟩
    have hcard_er : #(C.erase u) = 1 := by rw [Finset.card_erase_of_mem huC, hcard]
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hcard_er
    have hvC : v ∈ C.erase u := hv_eq ▸ Finset.mem_singleton_self v
    have hvu : v ≠ u := Finset.ne_of_mem_erase hvC
    have hadj : G.Adj u v := hcl huC (Finset.mem_of_mem_erase hvC) hvu.symm
    refine ⟨v, (G.mem_neighborFinset u v).mpr hadj, ?_⟩
    calc {u, v} = insert u {v} := rfl
      _ = insert u (C.erase u) := by rw [← hv_eq]
      _ = C := Finset.insert_erase huC

/-- Incidence double counting: $\sum_{u \in V} k_s(G, u) = s \, k_s(G)$ for every $s \ge 0$. -/
theorem sum_incidentCliqueCount (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) :
    ∑ u : V, incidentCliqueCount G s u = s * #(G.cliqueFinset s) := by
  simp_rw [incidentCliqueCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  have hrow : ∀ C ∈ G.cliqueFinset s, (∑ u : V, if u ∈ C then 1 else 0) = s := fun C hC ↦ by
    have hfC : (Finset.univ.filter fun u : V ↦ u ∈ C) = C := by ext u; simp
    rw [← Finset.card_filter, hfC, (G.mem_cliqueFinset_iff.mp hC).2]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Finset of vertices outside $C$ adjacent to every vertex of $C$. -/
@[expose] def cliqueExtFinset (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    Finset V :=
  Finset.univ.filter fun v ↦ v ∉ C ∧ ∀ u ∈ C, G.Adj u v

/-- Number $d_G(C)$ of common neighbors of $C$ outside $C$. -/
@[expose] def cliqueExtCount (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : ℕ :=
  #(cliqueExtFinset G C)

/-- Definitional unfolding of `PaperLib.SimpleGraph.cliqueExtCount`. -/
theorem cliqueExtCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    cliqueExtCount G C = #(cliqueExtFinset G C) :=
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.cliqueExtFinset`. -/
theorem mem_cliqueExtFinset_iff {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {v : V} :
    v ∈ cliqueExtFinset G C ↔ v ∉ C ∧ ∀ u ∈ C, G.Adj u v := by
  simp [cliqueExtFinset]

/-- Double counting $(s + 1)$-cliques via $s$-cliques and their common-neighbor extensions:
$\sum_{C \in \mathcal{K}_s(G)} d_G(C) = (s + 1) k_{s+1}(G)$. -/
theorem sum_cliqueExtCount (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) :
    ∑ C ∈ G.cliqueFinset s, cliqueExtCount G C = (s + 1) * #(G.cliqueFinset (s + 1)) := by
  simp_rw [cliqueExtCount_def]
  rw [← Finset.card_sigma]
  have h2 : (s + 1) * #(G.cliqueFinset (s + 1)) =
      #((G.cliqueFinset (s + 1)).sigma fun D ↦ D) := by
    rw [Finset.card_sigma]
    have hc : ∀ D ∈ G.cliqueFinset (s + 1), #D = s + 1 :=
      fun D hD ↦ (G.mem_cliqueFinset_iff.mp hD).2
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h2]
  refine Finset.card_bij (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_
  · rintro ⟨C, v⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hC, hv⟩
    rcases mem_cliqueExtFinset_iff.mp hv with ⟨hvC, hadj⟩
    rcases G.mem_cliqueFinset_iff.mp hC with ⟨hclC, hcardC⟩
    refine Finset.mem_sigma.mpr ⟨G.mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩, Finset.mem_insert_self v C⟩
    · rw [_root_.SimpleGraph.isClique_iff] at hclC ⊢
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | haC <;> rcases hb with rfl | hbC
      · exact (hab rfl).elim
      · exact (hadj b hbC).symm
      · exact hadj a haC
      · exact hclC haC hbC hab
    · rw [Finset.card_insert_of_notMem hvC, hcardC]
  · rintro ⟨C₁, v₁⟩ hp₁ ⟨C₂, v₂⟩ hp₂ heq
    rcases Sigma.mk.inj_iff.mp heq with ⟨hins, hv_eq⟩
    cases hv_eq
    have hv1 : v₁ ∉ C₁ := (mem_cliqueExtFinset_iff.mp (Finset.mem_sigma.mp hp₁).2).1
    have hv2 : v₁ ∉ C₂ := (mem_cliqueExtFinset_iff.mp (Finset.mem_sigma.mp hp₂).2).1
    have hC_eq : C₁ = C₂ := by
      dsimp at hins
      rw [← Finset.erase_insert hv1, ← Finset.erase_insert hv2, hins]
    subst hC_eq; rfl
  · rintro ⟨D, v⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hD, hvD⟩
    rcases G.mem_cliqueFinset_iff.mp hD with ⟨hclD, hcardD⟩
    refine ⟨⟨D.erase v, v⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
    · refine G.mem_cliqueFinset_iff.mpr ⟨hclD.subset ?_, ?_⟩
      · intro x hx; exact Finset.mem_of_mem_erase hx
      · rw [Finset.card_erase_of_mem hvD, hcardD, Nat.add_sub_cancel]
    · refine mem_cliqueExtFinset_iff.mpr ⟨Finset.notMem_erase v D, fun u hu ↦ ?_⟩
      exact hclD (Finset.mem_of_mem_erase hu) hvD (Finset.ne_of_mem_erase hu)
    · exact Sigma.ext (Finset.insert_erase hvD) HEq.rfl

end IncidentCliques

/-! ### 2. Moon–Moser Clique-Ratio Monotonicity and Multi-Step Clique Supersaturation -/

section MoonMoser

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_cliqueExtCount_erase_le (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ}
    (hs : 2 ≤ s) {C : Finset V} (hC : C ∈ G.cliqueFinset s) :
    ∑ u ∈ C, cliqueExtCount G (C.erase u) ≤
      (s - 1) * cliqueExtCount G C + Fintype.card V := by
  rcases G.mem_cliqueFinset_iff.mp hC with ⟨_, hcardC⟩
  have h1 : ∑ u ∈ C, cliqueExtCount G (C.erase u) =
      ∑ v : V, #(C.filter fun u ↦ v ∈ cliqueExtFinset G (C.erase u)) := by
    calc ∑ u ∈ C, cliqueExtCount G (C.erase u)
        = ∑ u ∈ C, ∑ v : V, if v ∈ cliqueExtFinset G (C.erase u) then 1 else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [cliqueExtCount_def, Finset.card_eq_sum_ones, ← Finset.sum_filter]
            refine Finset.sum_congr (s₁ := cliqueExtFinset G (C.erase u)) ?_ fun _ _ ↦ rfl
            ext v; simp
      _ = ∑ v : V, ∑ u ∈ C, if v ∈ cliqueExtFinset G (C.erase u) then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ v : V, #(C.filter fun u ↦ v ∈ cliqueExtFinset G (C.erase u)) := by
            refine Finset.sum_congr rfl fun v _ ↦ (Finset.card_filter _ _).symm
  have h2 : (s - 1) * cliqueExtCount G C + Fintype.card V =
      ∑ v : V, ((if v ∈ cliqueExtFinset G C then s - 1 else 0) + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    congr 1
    rw [cliqueExtCount_def, Finset.card_eq_sum_ones, Finset.mul_sum, mul_one, ← Finset.sum_filter]
    refine Finset.sum_congr (s₁ := cliqueExtFinset G C) ?_ fun _ _ ↦ rfl
    ext v; simp
  rw [h1, h2]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  by_cases hvC : v ∈ C
  · have hnot_ext : v ∉ cliqueExtFinset G C := fun h ↦ (mem_cliqueExtFinset_iff.mp h).1 hvC
    simp only [hnot_ext, ↓reduceIte, zero_add]
    have hsub : (C.filter fun u ↦ v ∈ cliqueExtFinset G (C.erase u)) ⊆ {v} := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨_, hv_er⟩
      have hnot_er : v ∉ C.erase u := (mem_cliqueExtFinset_iff.mp hv_er).1
      rw [Finset.mem_singleton]
      by_contra huv
      exact hnot_er (Finset.mem_erase.mpr ⟨Ne.symm huv, hvC⟩)
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton v)
  · by_cases hv_ext : v ∈ cliqueExtFinset G C
    · simp only [hv_ext, ↓reduceIte, show s - 1 + 1 = s by omega]
      exact (Finset.card_filter_le C _).trans_eq hcardC
    · simp only [hv_ext, ↓reduceIte, zero_add]
      have hnot_all : ¬ ∀ u ∈ C, G.Adj u v := fun hall ↦
        hv_ext (mem_cliqueExtFinset_iff.mpr ⟨hvC, hall⟩)
      push Not at hnot_all
      rcases hnot_all with ⟨u₀, hu₀C, hnadj₀⟩
      have hsub : (C.filter fun u ↦ v ∈ cliqueExtFinset G (C.erase u)) ⊆ {u₀} := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨_, hv_er⟩
        rw [Finset.mem_singleton]
        by_contra hu_ne
        have hu₀_er : u₀ ∈ C.erase u := Finset.mem_erase.mpr ⟨Ne.symm hu_ne, hu₀C⟩
        exact hnadj₀ ((mem_cliqueExtFinset_iff.mp hv_er).2 u₀ hu₀_er)
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton u₀)

private lemma sum_cliqueExtCount_erase_eq_sum_sq (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : ℕ} (hs : 1 ≤ s) :
    ∑ C ∈ G.cliqueFinset s, ∑ u ∈ C, cliqueExtCount G (C.erase u) =
      ∑ B ∈ G.cliqueFinset (s - 1), cliqueExtCount G B ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  rw [← Finset.sum_sigma (G.cliqueFinset (m + 1)) (fun C ↦ C)
    (fun p ↦ cliqueExtCount G (p.1.erase p.2))]
  have hrhs : ∑ B ∈ G.cliqueFinset m, cliqueExtCount G B ^ 2 =
      ∑ p ∈ (G.cliqueFinset m).sigma (cliqueExtFinset G), cliqueExtCount G p.1 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    dsimp only
    rw [Finset.sum_const, ← cliqueExtCount_def, smul_eq_mul, sq]
  change (∑ p ∈ (G.cliqueFinset (m + 1)).sigma (fun C ↦ C),
      cliqueExtCount G (p.1.erase p.2)) =
    ∑ B ∈ G.cliqueFinset m, cliqueExtCount G B ^ 2
  rw [hrhs]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨C, u⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hC, huC⟩
    rcases G.mem_cliqueFinset_iff.mp hC with ⟨hclC, hcardC⟩
    refine Finset.mem_sigma.mpr ⟨G.mem_cliqueFinset_iff.mpr ⟨hclC.subset ?_, ?_⟩, ?_⟩
    · intro x hx; exact Finset.mem_of_mem_erase hx
    · rw [Finset.card_erase_of_mem huC, hcardC, Nat.add_sub_cancel]
    · exact mem_cliqueExtFinset_iff.mpr ⟨Finset.notMem_erase u C,
        fun w hw ↦ hclC (Finset.mem_of_mem_erase hw) huC (Finset.ne_of_mem_erase hw)⟩
  · rintro ⟨C₁, u₁⟩ hp₁ ⟨C₂, u₂⟩ hp₂ heq
    rcases Sigma.mk.inj_iff.mp heq with ⟨her, hu_eq⟩
    cases hu_eq
    have hu1 : u₁ ∈ C₁ := (Finset.mem_sigma.mp hp₁).2
    have hu2 : u₁ ∈ C₂ := (Finset.mem_sigma.mp hp₂).2
    have hC_eq : C₁ = C₂ := by
      dsimp at her
      rw [← Finset.insert_erase hu1, ← Finset.insert_erase hu2, her]
    subst hC_eq; rfl
  · rintro ⟨B, u⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hB, hu⟩
    rcases mem_cliqueExtFinset_iff.mp hu with ⟨huB, hadj⟩
    rcases G.mem_cliqueFinset_iff.mp hB with ⟨hclB, hcardB⟩
    refine ⟨⟨insert u B, u⟩, Finset.mem_sigma.mpr ⟨G.mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩,
      Finset.mem_insert_self u B⟩, ?_⟩
    · rw [_root_.SimpleGraph.isClique_iff] at hclB ⊢
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | haB <;> rcases hb with rfl | hbB
      · exact (hab rfl).elim
      · exact (hadj b hbB).symm
      · exact hadj a haB
      · exact hclB haB hbB hab
    · rw [Finset.card_insert_of_notMem huB, hcardB]
    · exact Sigma.ext (Finset.erase_insert huB) HEq.rfl

/-- Clique-count downward positivity: if $t \ge s$ and $k_t(G) > 0$, then $k_s(G) > 0$. -/
theorem card_cliqueFinset_pos_of_le (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℕ}
    (hst : s ≤ t) (ht : 0 < #(G.cliqueFinset t)) :
    0 < #(G.cliqueFinset s) := by
  obtain ⟨D, hD⟩ := Finset.card_pos.mp ht
  rcases G.mem_cliqueFinset_iff.mp hD with ⟨hclD, hcardD⟩
  obtain ⟨C, hCD, hcardC⟩ := Finset.exists_subset_card_eq (hcardD ▸ hst)
  exact Finset.card_pos.mpr ⟨C, G.mem_cliqueFinset_iff.mpr
    ⟨hclD.subset (Finset.coe_subset.mpr hCD), hcardC⟩⟩

/-- **Moon–Moser / Khadžiivanov–Nikiforov Single-Step Clique-Ratio Inequality**: if $s \ge 2$ and
$k_s(G) > 0$, then $k_{s-1}(G) > 0$ and
$\frac{s k_s(G)}{(s - 1) k_{s-1}(G)} - \frac{|V|}{s - 1} \le
\frac{(s + 1) k_{s+1}(G)}{s k_s(G)} - \frac{|V|}{s}$. -/
theorem moon_moser_clique_step (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ} (hs : 2 ≤ s)
    (hks : 0 < #(G.cliqueFinset s)) :
    0 < #(G.cliqueFinset (s - 1)) ∧
      ((s : ℝ) * #(G.cliqueFinset s)) / (((s - 1 : ℕ) : ℝ) * #(G.cliqueFinset (s - 1))) -
          (Fintype.card V : ℝ) / ((s - 1 : ℕ) : ℝ) ≤
        (((s + 1 : ℕ) : ℝ) * #(G.cliqueFinset (s + 1))) / ((s : ℝ) * #(G.cliqueFinset s)) -
          (Fintype.card V : ℝ) / (s : ℝ) := by
  have hks_prev : 0 < #(G.cliqueFinset (s - 1)) :=
    card_cliqueFinset_pos_of_le G (Nat.sub_le s 1) hks
  refine ⟨hks_prev, ?_⟩
  have hsum_ub_nat :
      ∑ B ∈ G.cliqueFinset (s - 1), cliqueExtCount G B ^ 2 ≤
        (s - 1) * ((s + 1) * #(G.cliqueFinset (s + 1))) +
          Fintype.card V * #(G.cliqueFinset s) := by
    rw [← sum_cliqueExtCount_erase_eq_sum_sq G (by omega : 1 ≤ s)]
    calc ∑ C ∈ G.cliqueFinset s, ∑ u ∈ C, cliqueExtCount G (C.erase u)
        ≤ ∑ C ∈ G.cliqueFinset s, ((s - 1) * cliqueExtCount G C + Fintype.card V) :=
          Finset.sum_le_sum fun C hC ↦ sum_cliqueExtCount_erase_le G hs hC
      _ = (s - 1) * (∑ C ∈ G.cliqueFinset s, cliqueExtCount G C) +
            #(G.cliqueFinset s) * Fintype.card V := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
      _ = (s - 1) * ((s + 1) * #(G.cliqueFinset (s + 1))) +
            Fintype.card V * #(G.cliqueFinset s) := by
          rw [sum_cliqueExtCount G s, mul_comm #(G.cliqueFinset s)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (G.cliqueFinset (s - 1))
    (fun _ ↦ (1 : ℝ)) (fun B ↦ (cliqueExtCount G B : ℝ))
  have hsum_ext_prev :
      ∑ B ∈ G.cliqueFinset (s - 1), (cliqueExtCount G B : ℝ) =
        (s : ℝ) * #(G.cliqueFinset s) := by
    have hnat := sum_cliqueExtCount G (s - 1)
    rw [show s - 1 + 1 = s by omega] at hnat
    exact_mod_cast hnat
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsum_ext_prev] at hcs
  have hquad_real :
      ((s : ℝ) * #(G.cliqueFinset s)) ^ 2 ≤
        (#(G.cliqueFinset (s - 1)) : ℝ) *
          (((s - 1 : ℕ) : ℝ) * (((s + 1 : ℕ) : ℝ) * #(G.cliqueFinset (s + 1))) +
            (Fintype.card V : ℝ) * #(G.cliqueFinset s)) := by
    refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact_mod_cast hsum_ub_nat
  have hs_pos : (0 : ℝ) < s := by positivity
  have hs1_pos : (0 : ℝ) < (s - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hks_pos : (0 : ℝ) < #(G.cliqueFinset s) := Nat.cast_pos.mpr hks
  have hkp_pos : (0 : ℝ) < #(G.cliqueFinset (s - 1)) := Nat.cast_pos.mpr hks_prev
  have hs1_cast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
  have hs_succ_cast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := Nat.cast_add_one s
  have hden_pos : 0 < ((s - 1 : ℕ) : ℝ) * #(G.cliqueFinset (s - 1)) *
      ((s : ℝ) * #(G.cliqueFinset s)) := by positivity
  rw [sub_le_sub_iff]
  -- Clear strictly positive denominators:
  have hgoal_mul :
      ((((s : ℝ) * #(G.cliqueFinset s)) / (((s - 1 : ℕ) : ℝ) * #(G.cliqueFinset (s - 1))) +
          (Fintype.card V : ℝ) / (s : ℝ)) -
        (((s + 1 : ℕ) : ℝ) * #(G.cliqueFinset (s + 1)) / ((s : ℝ) * #(G.cliqueFinset s)) +
          (Fintype.card V : ℝ) / ((s - 1 : ℕ) : ℝ))) *
        (((s - 1 : ℕ) : ℝ) * #(G.cliqueFinset (s - 1)) * ((s : ℝ) * #(G.cliqueFinset s))) ≤ 0 := by
    have hne1 : ((s - 1 : ℕ) : ℝ) ≠ 0 := hs1_pos.ne'
    have hne2 : (#(G.cliqueFinset (s - 1)) : ℝ) ≠ 0 := hkp_pos.ne'
    have hne3 : (s : ℝ) ≠ 0 := hs_pos.ne'
    have hne4 : (#(G.cliqueFinset s) : ℝ) ≠ 0 := hks_pos.ne'
    have hid :
        ((((s : ℝ) * #(G.cliqueFinset s)) / (((s - 1 : ℕ) : ℝ) * #(G.cliqueFinset (s - 1))) +
            (Fintype.card V : ℝ) / (s : ℝ)) -
          (((s + 1 : ℕ) : ℝ) * #(G.cliqueFinset (s + 1)) / ((s : ℝ) * #(G.cliqueFinset s)) +
            (Fintype.card V : ℝ) / ((s - 1 : ℕ) : ℝ))) *
          (((s - 1 : ℕ) : ℝ) * #(G.cliqueFinset (s - 1)) * ((s : ℝ) * #(G.cliqueFinset s))) =
        ((s : ℝ) * #(G.cliqueFinset s)) ^ 2 -
          (#(G.cliqueFinset (s - 1)) : ℝ) *
            (((s - 1 : ℕ) : ℝ) * (((s + 1 : ℕ) : ℝ) * #(G.cliqueFinset (s + 1))) +
              (Fintype.card V : ℝ) * #(G.cliqueFinset s)) := by
      field_simp
      rw [hs1_cast, hs_succ_cast]
      ring
    linarith
  have hneg := nonpos_of_mul_nonpos_left hgoal_mul hden_pos
  linarith

/-- **Moon–Moser Two-Parameter Clique-Ratio Monotonicity**: if $1 \le s \le t$ and $k_t(G) > 0$,
then $k_s(G) > 0$ and
$\frac{(s + 1) k_{s+1}(G)}{s k_s(G)} - \frac{|V|}{s} \le
\frac{(t + 1) k_{t+1}(G)}{t k_t(G)} - \frac{|V|}{t}$. -/
theorem moon_moser_clique_mono (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℕ}
    (hs : 1 ≤ s) (hst : s ≤ t) (hkt : 0 < #(G.cliqueFinset t)) :
    0 < #(G.cliqueFinset s) ∧
      (((s + 1 : ℕ) : ℝ) * #(G.cliqueFinset (s + 1))) / ((s : ℝ) * #(G.cliqueFinset s)) -
          (Fintype.card V : ℝ) / (s : ℝ) ≤
        (((t + 1 : ℕ) : ℝ) * #(G.cliqueFinset (t + 1))) / ((t : ℝ) * #(G.cliqueFinset t)) -
          (Fintype.card V : ℝ) / (t : ℝ) := by
  refine ⟨card_cliqueFinset_pos_of_le G hst hkt, ?_⟩
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ m hsm ih =>
    have hkm : 0 < #(G.cliqueFinset m) := card_cliqueFinset_pos_of_le G (Nat.le_succ m) hkt
    have hstep := (moon_moser_clique_step G (by omega : 2 ≤ m + 1) hkt).2
    simp only [Nat.add_sub_cancel] at hstep
    exact (ih hkm).trans hstep

/-- Specialization of `PaperLib.SimpleGraph.moon_moser_clique_mono` to
$1 \le s \le t < \omega(G)$. -/
theorem moon_moser_clique_mono_of_lt_cliqueNum (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℕ}
    (hs : 1 ≤ s) (hst : s ≤ t) (htω : t < G.cliqueNum) :
    (((s + 1 : ℕ) : ℝ) * #(G.cliqueFinset (s + 1))) / ((s : ℝ) * #(G.cliqueFinset s)) -
        (Fintype.card V : ℝ) / (s : ℝ) ≤
      (((t + 1 : ℕ) : ℝ) * #(G.cliqueFinset (t + 1))) / ((t : ℝ) * #(G.cliqueFinset t)) -
        (Fintype.card V : ℝ) / (t : ℝ) := by
  obtain ⟨D, hD⟩ := G.exists_isNClique_cliqueNum
  have hkt_top : 0 < #(G.cliqueFinset G.cliqueNum) :=
    Finset.card_pos.mpr ⟨D, G.mem_cliqueFinset_iff.mpr hD⟩
  exact (moon_moser_clique_mono G hs hst
    (card_cliqueFinset_pos_of_le G htω.le hkt_top)).2

/-- Exact product identity $\prod_{t=1}^{r-1} \frac{r - t}{r t} = \frac{1}{r^{r-1}}$ for
$r \ge 1$. -/
theorem prod_turan_step_zero {r : ℕ} (hr : 1 ≤ r) :
    (∏ t ∈ Finset.Icc 1 (r - 1), (((r - t : ℕ) : ℝ) / ((r : ℝ) * t))) =
      1 / (r : ℝ) ^ (r - 1) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hdiv : (∏ t ∈ Finset.Icc 1 (r - 1), (((r - t : ℕ) : ℝ) / ((r : ℝ) * t))) =
      (∏ t ∈ Finset.Icc 1 (r - 1), ((r - t : ℕ) : ℝ)) /
        ((∏ _t ∈ Finset.Icc 1 (r - 1), (r : ℝ)) * ∏ t ∈ Finset.Icc 1 (r - 1), (t : ℝ)) := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have hreflect : (∏ t ∈ Finset.Icc 1 (r - 1), ((r - t : ℕ) : ℝ)) =
      ∏ t ∈ Finset.Icc 1 (r - 1), (t : ℝ) := by
    refine Finset.prod_bij (fun t _ ↦ r - t) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro t ht
      rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      rcases Finset.mem_Icc.mp ht₁ with ⟨_, h1⟩
      rcases Finset.mem_Icc.mp ht₂ with ⟨_, h2⟩
      omega
    · intro t ht
      rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩
      exact ⟨r - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hprod_pos : 0 < ∏ t ∈ Finset.Icc 1 (r - 1), (t : ℝ) :=
    Finset.prod_pos fun t ht ↦ Nat.cast_pos.mpr (Finset.mem_Icc.mp ht).1
  have hcard : #(Finset.Icc 1 (r - 1)) = r - 1 := by simp
  rw [hdiv, hreflect, Finset.prod_const, hcard]
  have : ∏ t ∈ Finset.Icc 1 (r - 1), (t : ℝ) ≠ 0 := hprod_pos.ne'
  have : (r : ℝ) ^ (r - 1) ≠ 0 := (pow_pos hr_pos _).ne'
  field_simp

private lemma clique_supersat_prod_step_one
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr1 : 1 ≤ r) (hrω : r < G.cliqueNum)
    (hk_pos : ∀ t, t ≤ r + 1 → (0 : ℝ) < #(G.cliqueFinset t))
    {α : ℝ} (hfac_pos : ∀ t ∈ Finset.Icc 1 r, 0 < ((r - t : ℕ) : ℝ) / ((r : ℝ) * t) + α)
    (hs1_cond : (Fintype.card V : ℝ) ^ 2 * (((r - 1 : ℕ) : ℝ) / ((r : ℝ) * (1 : ℕ)) + α) ≤
      ((1 + 1 : ℕ) : ℝ) * #(G.cliqueFinset 2)) :
    (Fintype.card V : ℝ) ^ (r + 1) *
        (∏ t ∈ Finset.Icc 1 r, (((r - t : ℕ) : ℝ) / ((r : ℝ) * t) + α)) ≤
      ((r + 1 : ℕ) : ℝ) * #(G.cliqueFinset (r + 1)) := by
  let n : ℝ := (Fintype.card V : ℝ)
  let factor (t : ℕ) : ℝ := ((r - t : ℕ) : ℝ) / ((r : ℝ) * t) + α
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hn_pos : 0 < n := by
    have hk1 := hk_pos 1 (by omega)
    rwa [card_cliqueFinset_one G] at hk1
  have hrat_all : ∀ t ∈ Finset.Icc 1 r,
      n * factor t * ((t : ℝ) * #(G.cliqueFinset t)) ≤
        ((t + 1 : ℕ) : ℝ) * #(G.cliqueFinset (t + 1)) := by
    intro t ht
    rcases Finset.mem_Icc.mp ht with ⟨ht1, htr⟩
    have hmm :=
      moon_moser_clique_mono_of_lt_cliqueNum G le_rfl ht1 (lt_of_le_of_lt htr hrω)
    rw [card_cliqueFinset_one G] at hmm
    change (((1 + 1 : ℕ) : ℝ) * #(G.cliqueFinset 2)) / (((1 : ℕ) : ℝ) * n) - n / ((1 : ℕ) : ℝ) ≤
      (((t + 1 : ℕ) : ℝ) * #(G.cliqueFinset (t + 1))) / ((t : ℝ) * #(G.cliqueFinset t)) -
        n / (t : ℝ) at hmm
    have h1_lb : (α - 1 / (r : ℝ)) * n ≤
        (((1 + 1 : ℕ) : ℝ) * #(G.cliqueFinset 2)) / (((1 : ℕ) : ℝ) * n) -
          n / ((1 : ℕ) : ℝ) := by
      have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
      have hsub : ((r - 1 : ℕ) : ℝ) / (r : ℝ) = 1 - 1 / (r : ℝ) := by
        rw [Nat.cast_sub hr1, Nat.cast_one]; field_simp
      have hdiv : n * factor 1 ≤ (((1 + 1 : ℕ) : ℝ) * #(G.cliqueFinset 2)) / n :=
        (le_div_iff₀ hn_pos).mpr (by
          change n ^ 2 * factor 1 ≤ _ at hs1_cond; nlinarith [hs1_cond])
      have hfac1 : factor 1 = 1 - 1 / (r : ℝ) + α := by
        dsimp [factor]; rw [Nat.cast_one, mul_one, hsub]
      rw [hfac1] at hdiv
      push_cast at hdiv ⊢
      rw [one_mul, div_one]
      linarith
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
    have hkt_pos : (0 : ℝ) < #(G.cliqueFinset t) := hk_pos t (by omega)
    have hft : n / (t : ℝ) + (α - 1 / (r : ℝ)) * n = n * factor t := by
      dsimp [factor]
      rw [Nat.cast_sub htr]
      have : (r : ℝ) ≠ 0 := hr_pos.ne'
      have : (t : ℝ) ≠ 0 := ht_pos.ne'
      field_simp; ring
    have hrat_t : n * factor t ≤
        (((t + 1 : ℕ) : ℝ) * #(G.cliqueFinset (t + 1))) /
          ((t : ℝ) * #(G.cliqueFinset t)) := by
      linarith [h1_lb.trans hmm]
    exact (le_div_iff₀ (mul_pos ht_pos hkt_pos)).mp hrat_t
  have htele : ∀ m ≤ r,
      n ^ (m + 1) * (∏ t ∈ Finset.Icc 1 m, factor t) ≤
        ((m + 1 : ℕ) : ℝ) * #(G.cliqueFinset (m + 1)) := by
    intro m
    induction m with
    | zero => intro _; simp [card_cliqueFinset_one G, n]
    | succ m ih =>
      intro hmr
      have ihm := ih (by omega)
      have hm_step := hrat_all (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hmr⟩)
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
      have hn_fac_nn : 0 ≤ n * factor (m + 1) :=
        mul_nonneg hn_pos.le (hfac_pos (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hmr⟩)).le
      calc n ^ (m + 2) * (factor (m + 1) * ∏ t ∈ Finset.Icc 1 m, factor t)
          = (n * factor (m + 1)) * (n ^ (m + 1) * ∏ t ∈ Finset.Icc 1 m, factor t) := by ring
        _ ≤ (n * factor (m + 1)) * (((m + 1 : ℕ) : ℝ) * #(G.cliqueFinset (m + 1))) :=
            mul_le_mul_of_nonneg_left ihm hn_fac_nn
        _ ≤ ((m + 2 : ℕ) : ℝ) * #(G.cliqueFinset (m + 2)) := hm_step
  exact htele r le_rfl

/-- **Multi-Step Clique Supersaturation**: let $1 \le s \le r < \omega(G)$ and $\alpha \ge 0$. If
$(s + 1) k_{s+1}(G) \ge |V|^{s+1} \prod_{t=1}^s (\frac{r - t}{r t} + \alpha)$, then
$k_{r+1}(G) \ge \alpha \frac{r^2}{r + 1} (\frac{|V|}{r})^{r+1}$. -/
theorem clique_supersat_of_clique_lower (G : SimpleGraph V) [DecidableRel G.Adj] {s r : ℕ}
    (hs : 1 ≤ s) (hsr : s ≤ r) (hrω : r < G.cliqueNum) {α : ℝ} (hα : 0 ≤ α)
    (hcond :
      (Fintype.card V : ℝ) ^ (s + 1) *
          (∏ t ∈ Finset.Icc 1 s, (((r - t : ℕ) : ℝ) / ((r : ℝ) * t) + α)) ≤
        ((s + 1 : ℕ) : ℝ) * #(G.cliqueFinset (s + 1))) :
    α * ((r : ℝ) ^ 2 / ((r + 1 : ℕ) : ℝ)) * ((Fintype.card V : ℝ) / r) ^ (r + 1) ≤
      (#(G.cliqueFinset (r + 1)) : ℝ) := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp only [zero_mul]; exact Nat.cast_nonneg _
  obtain ⟨D, hD⟩ := G.exists_isNClique_cliqueNum
  have hkω : 0 < #(G.cliqueFinset G.cliqueNum) :=
    Finset.card_pos.mpr ⟨D, G.mem_cliqueFinset_iff.mpr hD⟩
  have hk_pos : ∀ t, t ≤ r + 1 → (0 : ℝ) < #(G.cliqueFinset t) := fun t ht ↦
    Nat.cast_pos.mpr (card_cliqueFinset_pos_of_le G (by omega : t ≤ G.cliqueNum) hkω)
  have hn_pos : (0 : ℝ) < Fintype.card V := by
    have hk1 : 0 < #(G.cliqueFinset 1) := card_cliqueFinset_pos_of_le G (by omega) hkω
    rw [card_cliqueFinset_one G] at hk1
    exact Nat.cast_pos.mpr hk1
  have hr1 : 1 ≤ r := hs.trans hsr
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  set n : ℝ := (Fintype.card V : ℝ)
  let factor (t : ℕ) : ℝ := ((r - t : ℕ) : ℝ) / ((r : ℝ) * t) + α
  have hfac_pos : ∀ t ∈ Finset.Icc 1 r, 0 < factor t := fun t ht ↦ by
    have ht1 : (0 : ℝ) < t := Nat.cast_pos.mpr (Finset.mem_Icc.mp ht).1
    have : 0 ≤ ((r - t : ℕ) : ℝ) / ((r : ℝ) * t) := by positivity
    dsimp [factor]; linarith
  -- Choose the smallest `m ∈ Icc 1 r` satisfying `cond m`:
  let P (m : ℕ) : Prop :=
    1 ≤ m ∧ m ≤ r ∧
      n ^ (m + 1) * (∏ t ∈ Finset.Icc 1 m, factor t) ≤
        ((m + 1 : ℕ) : ℝ) * #(G.cliqueFinset (m + 1))
  classical
  have hexP : ∃ m, P m := ⟨s, hs, hsr, hcond⟩
  let s₀ := Nat.find hexP
  have hs₀ : P s₀ := Nat.find_spec hexP
  rcases hs₀ with ⟨hs₀_ge, hs₀_le, hs₀_cond⟩
  -- Deduce `(r + 1) k_{r+1} ≥ n^{r+1} ∏_{t=1}^r factor t` in both cases `s₀ = 1` and `s₀ ≥ 2`:
  have hfull_prod :
      n ^ (r + 1) * (∏ t ∈ Finset.Icc 1 r, factor t) ≤
        ((r + 1 : ℕ) : ℝ) * #(G.cliqueFinset (r + 1)) := by
    rcases eq_or_lt_of_le hs₀_ge with hs₀_eq1 | hs₀_gt1
    · rw [← hs₀_eq1] at hs₀_cond
      simp only [Finset.Icc_self, Finset.prod_singleton] at hs₀_cond
      exact clique_supersat_prod_step_one G hr1 hrω hk_pos hfac_pos hs₀_cond
    · -- Case `s₀ ≥ 2`: `¬ P (s₀ - 1)` gives upper bound on `s₀ * k_{s₀}`:
      have hnot_prev : ¬ P (s₀ - 1) := Nat.find_min hexP (by omega : s₀ - 1 < s₀)
      have hprev_lt :
          ((s₀ : ℝ) * #(G.cliqueFinset s₀)) <
            n ^ s₀ * (∏ t ∈ Finset.Icc 1 (s₀ - 1), factor t) := by
        by_contra hge
        apply hnot_prev
        refine ⟨by omega, by omega, ?_⟩
        simpa [show s₀ - 1 + 1 = s₀ by omega] using not_lt.mp hge
      have hks₀_pos : 0 < (s₀ : ℝ) * #(G.cliqueFinset s₀) :=
        mul_pos (by positivity) (hk_pos s₀ (by omega))
      have hIcc_s₀ : Finset.Icc 1 s₀ = insert s₀ (Finset.Icc 1 (s₀ - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hs₀_prod : n ^ (s₀ + 1) * (∏ t ∈ Finset.Icc 1 s₀, factor t) =
          (n * factor s₀) * (n ^ s₀ * ∏ t ∈ Finset.Icc 1 (s₀ - 1), factor t) := by
        rw [hIcc_s₀, Finset.prod_insert (by simp; omega)]; ring
      have hrat_s₀ :
          n * factor s₀ ≤
            (((s₀ + 1 : ℕ) : ℝ) * #(G.cliqueFinset (s₀ + 1))) /
              ((s₀ : ℝ) * #(G.cliqueFinset s₀)) := by
        rw [le_div_iff₀ hks₀_pos]
        have h1 := mul_le_mul_of_nonneg_left hprev_lt.le
          (mul_nonneg hn_pos.le (hfac_pos s₀ (Finset.mem_Icc.mpr ⟨hs₀_ge, hs₀_le⟩)).le)
        linarith
      have htele2 : ∀ m, s₀ ≤ m → m ≤ r →
          n ^ (m + 1) * (∏ t ∈ Finset.Icc 1 m, factor t) ≤
            ((m + 1 : ℕ) : ℝ) * #(G.cliqueFinset (m + 1)) := by
        intro m hsm
        induction m, hsm using Nat.le_induction with
        | base => intro _; exact hs₀_cond
        | succ m hsm ih =>
          intro hmr
          have ihm := ih (by omega)
          have hmm := moon_moser_clique_mono_of_lt_cliqueNum G hs₀_ge
            (Nat.le_succ_of_le hsm) (lt_of_le_of_lt hmr hrω)
          have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * #(G.cliqueFinset (m + 1)) :=
            mul_pos (by positivity) (hk_pos (m + 1) (by omega))
          have halg : n * factor s₀ - n / (s₀ : ℝ) + n / ((m + 1 : ℕ) : ℝ) =
              n * factor (m + 1) := by
            dsimp [factor]
            rw [Nat.cast_sub hs₀_le, Nat.cast_sub hmr]
            have : (r : ℝ) ≠ 0 := hr_pos.ne'
            have : (s₀ : ℝ) ≠ 0 := by positivity
            have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp; ring
          have hstep_m :
              (n * factor (m + 1)) * (((m + 1 : ℕ) : ℝ) * #(G.cliqueFinset (m + 1))) ≤
                ((m + 2 : ℕ) : ℝ) * #(G.cliqueFinset (m + 2)) := by
            refine (le_div_iff₀ hm1_pos).mp ?_
            linarith
          have hIcc_m : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc_m, Finset.prod_insert (by simp)]
          have hn_fac_nn : 0 ≤ n * factor (m + 1) :=
            mul_nonneg hn_pos.le (hfac_pos (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hmr⟩)).le
          calc n ^ (m + 2) * (factor (m + 1) * ∏ t ∈ Finset.Icc 1 m, factor t)
              = (n * factor (m + 1)) *
                  (n ^ (m + 1) * ∏ t ∈ Finset.Icc 1 m, factor t) := by ring
            _ ≤ (n * factor (m + 1)) * (((m + 1 : ℕ) : ℝ) * #(G.cliqueFinset (m + 1))) :=
                mul_le_mul_of_nonneg_left ihm hn_fac_nn
            _ ≤ ((m + 2 : ℕ) : ℝ) * #(G.cliqueFinset (m + 2)) := hstep_m
      exact htele2 r hs₀_le le_rfl
  -- Lower bound `∏_{t=1}^r factor t ≥ α / r^{r-1}`:
  have hIcc_r : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hfac_r : factor r = α := by dsimp [factor]; simp
  have hprod_lb : α * (1 / (r : ℝ) ^ (r - 1)) ≤ ∏ t ∈ Finset.Icc 1 r, factor t := by
    rw [hIcc_r, Finset.prod_insert (by simp; omega), hfac_r, ← prod_turan_step_zero hr1]
    refine mul_le_mul_of_nonneg_left ?_ hα_pos.le
    gcongr with t _
    dsimp [factor]; linarith
  have hr1_pos : (0 : ℝ) < (r + 1 : ℕ) := by positivity
  have hpow_id :
      n ^ (r + 1) * (α * (1 / (r : ℝ) ^ (r - 1))) / ((r + 1 : ℕ) : ℝ) =
        α * ((r : ℝ) ^ 2 / ((r + 1 : ℕ) : ℝ)) * (n / r) ^ (r + 1) := by
    have hr_pow : (r : ℝ) ^ (r + 1) = (r : ℝ) ^ (r - 1) * (r : ℝ) ^ 2 := by
      rw [← pow_add, show r - 1 + 2 = r + 1 by omega]
    rw [div_pow, hr_pow]
    have : (r : ℝ) ^ (r - 1) ≠ 0 := (pow_pos hr_pos _).ne'
    have : (r : ℝ) ^ 2 ≠ 0 := (pow_pos hr_pos _).ne'
    have : ((r + 1 : ℕ) : ℝ) ≠ 0 := hr1_pos.ne'
    field_simp
  rw [← hpow_id, div_le_iff₀ hr1_pos, mul_comm _ (((r + 1 : ℕ) : ℝ))]
  exact (mul_le_mul_of_nonneg_left hprod_lb (pow_nonneg hn_pos.le _)).trans hfull_prod

/-- Concrete `[Nontrivial]` non-vacuity witness for Moon–Moser monotonicity and multi-step clique
supersaturation on the octahedron graph $K_{2, 2, 2}$ (`turanGraph 6 3` on `Fin 6`):
$|V| = 6$, $\omega(K_{2,2,2}) = 3$, $k_2 = 12$, $k_3 = 8$, activating
`PaperLib.SimpleGraph.clique_supersat_of_clique_lower` at $s = 1, r = 2, \alpha = 1/6 > 0$. -/
private theorem moon_moser_witness_octahedron :
    let G := turanGraph 6 3
    Nontrivial (Fin 6) ∧
      2 < G.cliqueNum ∧
      (Fintype.card (Fin 6) : ℝ) ^ 2 *
          (∏ t ∈ Finset.Icc 1 1, (((2 - t : ℕ) : ℝ) / ((2 : ℝ) * t) + (1 / 6 : ℝ))) ≤
        ((1 + 1 : ℕ) : ℝ) * #(G.cliqueFinset 2) ∧
      (1 / 6 : ℝ) * ((2 : ℝ) ^ 2 / ((2 + 1 : ℕ) : ℝ)) *
          ((Fintype.card (Fin 6) : ℝ) / 2) ^ 3 ≤
        (#(G.cliqueFinset 3) : ℝ) := by
  intro G
  have hnt : Nontrivial (Fin 6) := inferInstance
  have h3cl : G.IsNClique 3 {0, 1, 2} := by decide
  have hω : 2 < G.cliqueNum := by
    have hle : 3 ≤ G.cliqueNum := by
      simpa [h3cl.2] using h3cl.1.card_le_cliqueNum
    omega
  have hk2 : #(G.cliqueFinset 2) = 12 := by decide
  have hcond :
      (Fintype.card (Fin 6) : ℝ) ^ 2 *
          (∏ t ∈ Finset.Icc 1 1, (((2 - t : ℕ) : ℝ) / ((2 : ℝ) * t) + (1 / 6 : ℝ))) ≤
        ((1 + 1 : ℕ) : ℝ) * #(G.cliqueFinset 2) := by
    rw [Fintype.card_fin, hk2]; simp; norm_num
  exact ⟨hnt, hω, hcond,
    clique_supersat_of_clique_lower G le_rfl (by omega) hω (by norm_num) hcond⟩

end MoonMoser

end PaperLib.SimpleGraph
