module

public import PaperLib.Dynamics.Flow.Multiflow.ClosedRelation
public import Mathlib.Dynamics.Flow

import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Multiflows, Transposes, Streams, Orbits, and Upper Semicontinuity

This module defines continuous-time multiflows on topological spaces, their transposes,
embeddings of continuous flows and semiflows, streams and orbits, and K. J. Meyer's upper
semicontinuity theorem for closed subsets of $\mathbb{R} \times Z$ over compact spaces:

1. **Multiflows (`PaperLib.Dynamics.Multiflow`)**: closed subsets
   $\Phi \subseteq \mathbb{R}_{\ge 0} \times X \times X$ whose fixed-time slices
   $\Phi^t = \{(x, y) \mid (t, x, y) \in \Phi\}$ satisfy $\Phi^0 = \mathrm{id}_X$ and the
   semigroup law $\Phi^{s+t} = \Phi^s \circ_{\mathrm{rel}} \Phi^t$ for $s, t \ge 0$, with full
   `@[ext]` and `@[simp]` API, slice commutativity, closedness of fixed-time slices, and
   natural-multiple iterate identities (`PaperLib.Dynamics.Multiflow.slice_nsmul`).
2. **Transposes and flow embeddings**: the transpose multiflow
   `PaperLib.Dynamics.Multiflow.transpose` ($\Phi^*$), involution law, and canonical embeddings
   `PaperLib.Dynamics.Multiflow.ofFlow` and `PaperLib.Dynamics.Multiflow.ofSemiflow` from
   continuous flows and semiflows on Hausdorff spaces.
3. **Empty-image persistence and upper semicontinuity**: persistence of empty images
   (`PaperLib.Dynamics.Multiflow.image_empty_of_le`), Meyer's topological upper semicontinuity
   theorem (`PaperLib.Dynamics.Multiflow.upperSemicontinuous_closed_subset_prod`), the compact
   metric $\varepsilon$-thickening specialization
   (`PaperLib.Dynamics.Multiflow.upperSemicontinuous_closed_subset_prod_metric`), and upper
   semicontinuity of multiflow slices (`PaperLib.Dynamics.Multiflow.upperSemicontinuous_slice`,
   `PaperLib.Dynamics.Multiflow.upperSemicontinuous_slice_metric`).
4. **Streams and orbits**: forward and backward streams
   (`PaperLib.Dynamics.Multiflow.forwardStream`, `PaperLib.Dynamics.Multiflow.backwardStream`) and
   compatible forward and backward orbits (`PaperLib.Dynamics.Multiflow.IsForwardOrbit`,
   `PaperLib.Dynamics.Multiflow.IsBackwardOrbit`).
5. **Nontrivial concrete witnesses**: unit-speed circle rotation multiflow on `UnitAddCircle` and
   empty-image persistence for truncated translation on `Set.Icc (-1 : ℝ) 1`.

## Main declarations

* `PaperLib.Dynamics.Multiflow`, `PaperLib.Dynamics.Multiflow.slice`,
  `PaperLib.Dynamics.Multiflow.slice_zero`, `PaperLib.Dynamics.Multiflow.slice_add`,
  `PaperLib.Dynamics.Multiflow.slice_comm`, `PaperLib.Dynamics.Multiflow.isClosed_slice`,
  `PaperLib.Dynamics.Multiflow.slice_nsmul`.
* `PaperLib.Dynamics.Multiflow.transpose`, `PaperLib.Dynamics.Multiflow.slice_transpose`,
  `PaperLib.Dynamics.Multiflow.transpose_transpose`.
* `PaperLib.Dynamics.Multiflow.ofSemiflow`, `PaperLib.Dynamics.Multiflow.ofFlow`.
* `PaperLib.Dynamics.Multiflow.image_empty_of_le`,
  `PaperLib.Dynamics.Multiflow.upperSemicontinuous_closed_subset_prod`,
  `PaperLib.Dynamics.Multiflow.upperSemicontinuous_closed_subset_prod_metric`,
  `PaperLib.Dynamics.Multiflow.upperSemicontinuous_slice`,
  `PaperLib.Dynamics.Multiflow.upperSemicontinuous_slice_metric`.
* `PaperLib.Dynamics.Multiflow.forwardStream`, `PaperLib.Dynamics.Multiflow.backwardStream`,
  `PaperLib.Dynamics.Multiflow.IsForwardOrbit`, `PaperLib.Dynamics.Multiflow.IsBackwardOrbit`.

## References

* R. P. McGehee and T. Wiandt, *Conley decomposition for closed relations*,
  J. Difference Equ. Appl. 12 (2006), no. 1, 1–47, DOI: `10.1080/00207210500171620`.
* E. Akin, *The General Topology of Dynamical Systems*, Grad. Stud. Math. 1,
  Amer. Math. Soc., 2010, DOI: `10.1090/gsm/001`.
* C. Conley, *Isolated Invariant Sets and the Morse Index*, CBMS Reg. Conf. Ser. Math. 38,
  Amer. Math. Soc., 1978, DOI: `10.1090/cbms/038`.
* R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, 1989, ISBN `3-88538-006-4`.
-/

public section

open Set TopologicalSpace
open scoped NNReal SetRel

namespace PaperLib.Dynamics

/-- A **multiflow** on a topological space $X$ is a closed subset
$\Phi \subseteq \mathbb{R}_{\ge 0} \times X \times X$ whose fixed-time slices
$\Phi^t = \{(x, y) \mid (t, x, y) \in \Phi\}$ satisfy $\Phi^0 = \mathrm{id}_X$ and the semigroup
law $\Phi^{s+t} = \Phi^s \circ_{\mathrm{rel}} \Phi^t$ for all $s, t \in \mathbb{R}_{\ge 0}$. -/
@[ext]
structure Multiflow (X : Type*) [TopologicalSpace X] where
  /-- The underlying closed subset of $\mathbb{R}_{\ge 0} \times X \times X$. -/
  carrier : Set (ℝ≥0 × X × X)
  /-- Closedness of the multiflow graph in $\mathbb{R}_{\ge 0} \times X \times X$. -/
  isClosed' : IsClosed carrier
  /-- Initial-time condition $\Phi^0 = \mathrm{id}_X$. -/
  slice_zero' : {p : X × X | ((0 : ℝ≥0), p.1, p.2) ∈ carrier} = SetRel.id
  /-- Semigroup law $\Phi^{s+t} = \Phi^s \circ_{\mathrm{rel}} \Phi^t$ for all $s, t \ge 0$. -/
  slice_add' : ∀ s t : ℝ≥0,
    {p : X × X | (s + t, p.1, p.2) ∈ carrier} =
      {p : X × X | (s, p.1, p.2) ∈ carrier} ○ {p : X × X | (t, p.1, p.2) ∈ carrier}

namespace Multiflow

section Basic

variable {X : Type*} [TopologicalSpace X]

/-- The fixed-time relation slice $\Phi^t = \{(x, y) \in X \times X \mid (t, x, y) \in \Phi\}$. -/
@[expose]
def slice (Φ : Multiflow X) (t : ℝ≥0) : SetRel X X :=
  {p : X × X | (t, p.1, p.2) ∈ Φ.carrier}

/-- Function coercion sending a multiflow $\Phi$ and time $t \ge 0$ to its slice $\Phi^t$. -/
instance : CoeFun (Multiflow X) (fun _ ↦ ℝ≥0 → SetRel X X) :=
  ⟨slice⟩

/-- Definitional equality for `Multiflow.slice`. -/
lemma slice_def (Φ : Multiflow X) (t : ℝ≥0) :
    Φ.slice t = {p : X × X | (t, p.1, p.2) ∈ Φ.carrier} := rfl

@[simp, grind =]
lemma mem_slice_iff {Φ : Multiflow X} {t : ℝ≥0} {x y : X} :
    (x, y) ∈ Φ t ↔ (t, x, y) ∈ Φ.carrier := Iff.rfl

@[simp]
lemma isClosed_carrier (Φ : Multiflow X) : IsClosed Φ.carrier :=
  Φ.isClosed'

/-- Each fixed-time slice $\Phi^t$ of a multiflow is a closed relation on $X$. -/
@[simp]
lemma isClosed_slice (Φ : Multiflow X) (t : ℝ≥0) : IsClosed (Φ t) := by
  have heq : (Φ t : Set (X × X)) = (fun p : X × X ↦ (t, p)) ⁻¹' Φ.carrier := rfl
  rw [heq]
  exact Φ.isClosed'.preimage (continuous_const.prodMk continuous_id)

@[simp]
lemma slice_zero (Φ : Multiflow X) : Φ 0 = SetRel.id :=
  Φ.slice_zero'

/-- Semigroup addition law on fixed-time slices: $\Phi^{s+t} = \Phi^s \circ \Phi^t$. -/
theorem slice_add (Φ : Multiflow X) (s t : ℝ≥0) :
    Φ (s + t) = Φ s ○ Φ t :=
  Φ.slice_add' s t

/-- Fixed-time slices of a multiflow commute: $\Phi^s \circ \Phi^t = \Phi^t \circ \Phi^s$. -/
theorem slice_comm (Φ : Multiflow X) (s t : ℝ≥0) :
    Φ s ○ Φ t = Φ t ○ Φ s := by
  rw [← Φ.slice_add s t, ← Φ.slice_add t s, add_comm]

/-- Fixed-time slice images satisfy $\Phi^{s+t}(S) = \Phi^t(\Phi^s(S))$. -/
theorem image_slice_add (Φ : Multiflow X) (s t : ℝ≥0) (S : Set X) :
    (Φ (s + t)).image S = (Φ t).image ((Φ s).image S) := by
  rw [Φ.slice_add s t, SetRel.image_comp]

/-- Natural multiples of a fixed time correspond to relational iterates:
$\Phi^{n \cdot t} = (\Phi^t)^n$. -/
theorem slice_nsmul (Φ : Multiflow X) (n : ℕ) (t : ℝ≥0) :
    Φ (n • t) = PaperLib.SetRel.iterateComp (Φ t) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, Φ.slice_add, ih, PaperLib.SetRel.iterateComp_succ]

/-- Natural multiples expressed with multiplication satisfy $\Phi^{n t} = (\Phi^t)^n$. -/
@[simp]
theorem slice_nat_mul (Φ : Multiflow X) (n : ℕ) (t : ℝ≥0) :
    Φ ((n : ℝ≥0) * t) = PaperLib.SetRel.iterateComp (Φ t) n := by
  simpa only [nsmul_eq_mul] using Φ.slice_nsmul n t

/-- The **transpose** $\Phi^* = \{(t, y, x) \mid (t, x, y) \in \Phi\}$ of a multiflow $\Phi$ is
again a multiflow on $X$. -/
@[expose]
def transpose (Φ : Multiflow X) : Multiflow X where
  carrier := {q : ℝ≥0 × X × X | (q.1, q.2.2, q.2.1) ∈ Φ.carrier}
  isClosed' :=
    Φ.isClosed'.preimage
      (continuous_fst.prodMk ((continuous_snd.comp continuous_snd).prodMk
        (continuous_fst.comp continuous_snd)))
  slice_zero' := by
    ext ⟨x, y⟩
    have h0 := Set.ext_iff.1 Φ.slice_zero (y, x)
    simpa [mem_ofPred_eq, slice_def, eq_comm] using h0
  slice_add' s t := by
    ext ⟨x, y⟩
    have hcomm := Set.ext_iff.1 (congrArg SetRel.inv (Φ.slice_add t s)) (x, y)
    rw [add_comm t s, SetRel.inv_comp] at hcomm
    simpa [mem_ofPred_eq, slice_def, SetRel.mem_inv, SetRel.mem_comp] using hcomm

/-- Definitional equality for `Multiflow.transpose`. -/
lemma transpose_def (Φ : Multiflow X) :
    Φ.transpose.carrier = {q : ℝ≥0 × X × X | (q.1, q.2.2, q.2.1) ∈ Φ.carrier} := rfl

@[simp, grind =]
lemma mem_carrier_transpose {Φ : Multiflow X} {q : ℝ≥0 × X × X} :
    q ∈ Φ.transpose.carrier ↔ (q.1, q.2.2, q.2.1) ∈ Φ.carrier := Iff.rfl

@[simp, grind =]
lemma slice_transpose (Φ : Multiflow X) (t : ℝ≥0) :
    Φ.transpose t = (Φ t).inv := by
  ext ⟨x, y⟩
  simp [mem_slice_iff, SetRel.mem_inv]

@[simp]
lemma transpose_transpose (Φ : Multiflow X) :
    Φ.transpose.transpose = Φ := by
  ext ⟨t, x, y⟩
  simp

/-- Persistence of empty images: if $\Phi^s(S) = \emptyset$ for some $s \ge 0$, then
$\Phi^t(S) = \emptyset$ for all $t \ge s$. -/
theorem image_empty_of_le (Φ : Multiflow X) {S : Set X} {s t : ℝ≥0}
    (hs : (Φ s).image S = ∅) (hle : s ≤ t) :
    (Φ t).image S = ∅ := by
  obtain ⟨α, rfl⟩ := exists_add_of_le hle
  rw [Φ.image_slice_add, hs, SetRel.image_empty_right]

end Basic

section FlowEmbedding

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Every continuous semiflow $\varphi : \mathrm{Flow}\;\mathbb{R}_{\ge 0}\;X$ on a Hausdorff
space $X$ embeds canonically as a multiflow $\Phi_\varphi$. -/
@[expose]
def ofSemiflow (ϕ : Flow ℝ≥0 X) : Multiflow X where
  carrier := {q : ℝ≥0 × X × X | ϕ q.1 q.2.1 = q.2.2}
  isClosed' :=
    isClosed_eq
      (ϕ.continuous continuous_fst (continuous_fst.comp continuous_snd))
      (continuous_snd.comp continuous_snd)
  slice_zero' := by
    ext ⟨x, y⟩
    simp [SetRel.mem_id]
  slice_add' s t := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, SetRel.mem_comp]
    refine ⟨fun h ↦ ⟨ϕ s x, rfl, ?_⟩, fun ⟨z, hxz, hzy⟩ ↦ ?_⟩
    · rw [← h, add_comm s t, ϕ.map_add]
    · rw [← hzy, ← hxz, add_comm s t, ϕ.map_add]

@[simp, grind =]
lemma mem_ofSemiflow_carrier (ϕ : Flow ℝ≥0 X) (q : ℝ≥0 × X × X) :
    q ∈ (ofSemiflow ϕ).carrier ↔ ϕ q.1 q.2.1 = q.2.2 := Iff.rfl

lemma mem_ofSemiflow_slice (ϕ : Flow ℝ≥0 X) (t : ℝ≥0) (x y : X) :
    (x, y) ∈ ofSemiflow ϕ t ↔ ϕ t x = y := Iff.rfl

@[simp]
lemma ofSemiflow_image (ϕ : Flow ℝ≥0 X) (t : ℝ≥0) (S : Set X) :
    (ofSemiflow ϕ t).image S = ϕ t '' S := by
  ext y
  simp [SetRel.mem_image, slice_def, ofSemiflow]

/-- Every continuous $\mathbb{R}$-flow $\varphi : \mathrm{Flow}\;\mathbb{R}\;X$ on a Hausdorff
space $X$ embeds canonically as a multiflow by restricting to nonnegative times. -/
@[expose]
def ofFlow (ϕ : Flow ℝ X) : Multiflow X :=
  ofSemiflow (ϕ.restrictAddSubmonoid (.nonneg ℝ))

lemma mem_ofFlow_slice (ϕ : Flow ℝ X) (t : ℝ≥0) (x y : X) :
    (x, y) ∈ ofFlow ϕ t ↔ ϕ (t : ℝ) x = y := Iff.rfl

@[simp]
lemma ofFlow_image (ϕ : Flow ℝ X) (t : ℝ≥0) (S : Set X) :
    (ofFlow ϕ t).image S = ϕ (t : ℝ) '' S :=
  ofSemiflow_image (ϕ.restrictAddSubmonoid (.nonneg ℝ)) t S

end FlowEmbedding

section UpperSemicontinuity

/-- **K. J. Meyer's topological upper semicontinuity theorem**: if $Z$ is compact and
$K \subseteq \mathbb{R} \times Z$ is closed, then for every $t \in \mathbb{R}$ and every open
neighborhood $U \subseteq Z$ of the slice $K^t = \{z \mid (t, z) \in K\}$, there exists $\delta > 0$
such that $|s - t| < \delta$ implies $K^s \subseteq U$. -/
theorem upperSemicontinuous_closed_subset_prod {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {K : Set (ℝ × Z)} (hK : IsClosed K) (t : ℝ) {U : Set Z} (hU : IsOpen U)
    (hslice : {z : Z | (t, z) ∈ K} ⊆ U) :
    ∃ δ > (0 : ℝ), ∀ s : ℝ, |s - t| < δ → {z : Z | (s, z) ∈ K} ⊆ U := by
  let C : Set (ℝ × Z) := K ∩ (univ ×ˢ Uᶜ)
  have hC : IsClosed C := hK.inter (isClosed_univ.prod hU.isClosed_compl)
  have hproj : IsClosed (Prod.fst '' C) := isClosedMap_fst_of_compactSpace _ hC
  have ht : t ∉ Prod.fst '' C := by
    rintro ⟨⟨s, z⟩, ⟨hzK, _, hzU⟩, rfl⟩
    exact hzU (hslice hzK)
  have hopen : IsOpen (Prod.fst '' C)ᶜ := hproj.isOpen_compl
  rcases Metric.isOpen_iff.mp hopen t ht with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun s hs z hzK ↦ ?_⟩
  by_contra hzU
  have hs_mem : s ∈ Prod.fst '' C := ⟨(s, z), ⟨hzK, trivial, hzU⟩, rfl⟩
  have hball_mem : s ∈ Metric.ball t δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact hs
  exact hball hball_mem hs_mem

/-- **K. J. Meyer's metric upper semicontinuity theorem**: if $Z$ is a compact metric space and
$K \subseteq \mathbb{R} \times Z$ is closed, then for every $t \in \mathbb{R}$ and $\varepsilon > 0$
there exists $\delta > 0$ such that $|s - t| < \delta$ implies
$K^s \subseteq N_\varepsilon(K^t)$ (`Metric.thickening`). -/
theorem upperSemicontinuous_closed_subset_prod_metric {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    {K : Set (ℝ × Z)} (hK : IsClosed K) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ s : ℝ, |s - t| < δ →
      {z : Z | (s, z) ∈ K} ⊆ Metric.thickening ε {z : Z | (t, z) ∈ K} := by
  refine upperSemicontinuous_closed_subset_prod hK t Metric.isOpen_thickening fun z hz ↦ ?_
  rw [Metric.mem_thickening_iff]
  exact ⟨z, hz, by simpa using hε⟩

/-- Topological upper semicontinuity of fixed-time slices $t \mapsto \Phi^t$ for any multiflow on
a compact space $X$. -/
theorem upperSemicontinuous_slice {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (Φ : Multiflow X) (t : ℝ≥0) {U : Set (X × X)} (hU : IsOpen U) (hsub : Φ t ⊆ U) :
    ∃ δ > (0 : ℝ), ∀ s : ℝ≥0, |(s : ℝ) - (t : ℝ)| < δ → Φ s ⊆ U := by
  let emb : ℝ≥0 × X × X → ℝ × X × X := fun q ↦ ((q.1 : ℝ), q.2)
  let K : Set (ℝ × X × X) := emb '' Φ.carrier
  have hclosed_Ici : IsClosed (Set.Ici (0 : ℝ) ×ˢ (univ : Set (X × X))) :=
    isClosed_Ici.prod isClosed_univ
  have hK : IsClosed K := by
    let back : ℝ × X × X → ℝ≥0 × X × X := fun q ↦ (Real.toNNReal q.1, q.2)
    have hcont_back : Continuous back :=
      (continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd
    have heq : K = (Set.Ici (0 : ℝ) ×ˢ (univ : Set (X × X))) ∩ (back ⁻¹' Φ.carrier) := by
      ext ⟨r, p⟩
      simp only [K, emb, back, mem_image, mem_inter_iff, mem_prod, mem_Ici, mem_univ, and_true,
        mem_preimage]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨s, p'⟩, hs, hsp⟩
        obtain ⟨hsr, hp'⟩ := Prod.mk.inj hsp
        have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.coe_nonneg
        refine ⟨hsr ▸ hs0, ?_⟩
        rw [← hsr, Real.toNNReal_coe]
        exact hp' ▸ hs
      · rintro ⟨hr, hmem⟩
        refine ⟨(⟨r, hr⟩, p), ?_, rfl⟩
        have heq' : (Real.toNNReal r, p) = ((⟨r, hr⟩ : ℝ≥0), p) :=
          Prod.ext (Real.toNNReal_of_nonneg hr) rfl
        exact heq' ▸ hmem
    rw [heq]
    exact hclosed_Ici.inter (Φ.isClosed'.preimage hcont_back)
  have hslice : {p : X × X | ((t : ℝ), p) ∈ K} ⊆ U := by
    rintro p ⟨⟨s, p'⟩, hs, hsp⟩
    obtain ⟨hst, hp'⟩ := Prod.mk.inj hsp
    have hst' : s = t := Subtype.ext hst
    exact hsub (by rw [← hst', ← hp']; exact hs)
  obtain ⟨δ, hδ, h⟩ := upperSemicontinuous_closed_subset_prod hK (t : ℝ) hU hslice
  refine ⟨δ, hδ, fun s hs p hp ↦ h (s : ℝ) hs ⟨(s, p), hp, rfl⟩⟩

/-- Metric upper semicontinuity of fixed-time slices $t \mapsto \Phi^t$ in `WithLp p (X × X)`
for any multiflow on a compact metric space $X$. -/
theorem upperSemicontinuous_slice_metric {X : Type*} [MetricSpace X] [CompactSpace X]
    (p : ENNReal) [Fact (1 ≤ p)] (Φ : Multiflow X) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ s : ℝ≥0, |(s : ℝ) - (t : ℝ)| < δ →
      WithLp.toLp p '' Φ s ⊆ Metric.thickening ε (WithLp.toLp p '' Φ t) := by
  let U : Set (X × X) := WithLp.toLp p ⁻¹' Metric.thickening ε (WithLp.toLp p '' Φ t)
  have hU : IsOpen U :=
    Metric.isOpen_thickening.preimage (WithLp.prod_continuous_toLp p X X)
  have hsub : Φ t ⊆ U := by
    intro q hq
    rw [mem_preimage, Metric.mem_thickening_iff]
    exact ⟨WithLp.toLp p q, ⟨q, hq, rfl⟩, by simpa using hε⟩
  obtain ⟨δ, hδ, h⟩ := Φ.upperSemicontinuous_slice t hU hsub
  refine ⟨δ, hδ, fun s hs q hq ↦ ?_⟩
  rcases hq with ⟨q', hq', rfl⟩
  exact h s hs hq'

end UpperSemicontinuity

section StreamsAndOrbits

variable {X : Type*} [TopologicalSpace X]

/-- The **forward stream** of a multiflow $\Phi$ at $x \in X$ is the time-indexed family of sets
$t \mapsto \Phi^t(\{x\})$. -/
@[expose]
def forwardStream (Φ : Multiflow X) (x : X) (t : ℝ≥0) : Set X :=
  (Φ t).image {x}

/-- Definitional equality for `Multiflow.forwardStream`. -/
lemma forwardStream_def (Φ : Multiflow X) (x : X) (t : ℝ≥0) :
    Φ.forwardStream x t = (Φ t).image {x} := rfl

@[simp, grind =]
lemma mem_forwardStream_iff {Φ : Multiflow X} {x y : X} {t : ℝ≥0} :
    y ∈ Φ.forwardStream x t ↔ (t, x, y) ∈ Φ.carrier := by
  simp [forwardStream_def, SetRel.mem_image, mem_slice_iff]

/-- The **backward stream** of a multiflow $\Phi$ at $x \in X$ is the forward stream of the
transpose $\Phi^*$. -/
@[expose]
def backwardStream (Φ : Multiflow X) (x : X) (t : ℝ≥0) : Set X :=
  Φ.transpose.forwardStream x t

/-- Definitional equality for `Multiflow.backwardStream`. -/
lemma backwardStream_def (Φ : Multiflow X) (x : X) (t : ℝ≥0) :
    Φ.backwardStream x t = Φ.transpose.forwardStream x t := rfl

@[simp, grind =]
lemma mem_backwardStream_iff {Φ : Multiflow X} {x y : X} {t : ℝ≥0} :
    y ∈ Φ.backwardStream x t ↔ (t, y, x) ∈ Φ.carrier := by
  simp [backwardStream_def]

/-- A trajectory $y : \mathbb{R}_{\ge 0} \to X$ is a **forward orbit** of $\Phi$ at $x \in X$ if
$y(0) = x$ and $(y(s), y(t)) \in \Phi^{t - s}$ for all $s \le t$. -/
@[expose]
def IsForwardOrbit (Φ : Multiflow X) (x : X) (y : ℝ≥0 → X) : Prop :=
  y 0 = x ∧ ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (y s, y t) ∈ Φ (t - s)

/-- Definitional equality for `Multiflow.IsForwardOrbit`. -/
lemma isForwardOrbit_def (Φ : Multiflow X) (x : X) (y : ℝ≥0 → X) :
    Φ.IsForwardOrbit x y = (y 0 = x ∧ ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (y s, y t) ∈ Φ (t - s)) := rfl

@[grind =]
lemma isForwardOrbit_iff {Φ : Multiflow X} {x : X} {y : ℝ≥0 → X} :
    Φ.IsForwardOrbit x y ↔ y 0 = x ∧ ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (y s, y t) ∈ Φ (t - s) :=
  Iff.rfl

/-- Any forward orbit $y$ at $x$ satisfies $y(t) \in \Phi^t(x)$ for all $t \ge 0$. -/
lemma IsForwardOrbit.mem_forwardStream {Φ : Multiflow X} {x : X} {y : ℝ≥0 → X}
    (hy : Φ.IsForwardOrbit x y) (t : ℝ≥0) :
    y t ∈ Φ.forwardStream x t := by
  have hmem := hy.2 (zero_le : (0 : ℝ≥0) ≤ t)
  simp only [tsub_zero, hy.1, mem_slice_iff] at hmem
  exact mem_forwardStream_iff.mpr hmem

/-- A trajectory $x : \mathbb{R}_{\ge 0} \to X$ is a **backward orbit** of $\Phi$ at $y \in X$ if it
is a forward orbit of $\Phi^*$ at $y$. -/
@[expose]
def IsBackwardOrbit (Φ : Multiflow X) (y : X) (x : ℝ≥0 → X) : Prop :=
  Φ.transpose.IsForwardOrbit y x

/-- Definitional equality for `Multiflow.IsBackwardOrbit`. -/
lemma isBackwardOrbit_def (Φ : Multiflow X) (y : X) (x : ℝ≥0 → X) :
    Φ.IsBackwardOrbit y x = Φ.transpose.IsForwardOrbit y x := rfl

@[grind =]
lemma isBackwardOrbit_iff {Φ : Multiflow X} {y : X} {x : ℝ≥0 → X} :
    Φ.IsBackwardOrbit y x ↔ x 0 = y ∧ ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (x t, x s) ∈ Φ (t - s) := by
  simp [isBackwardOrbit_def, isForwardOrbit_iff, mem_slice_iff]

end StreamsAndOrbits

section Witnesses

/-- Unit-speed rotation flow on `UnitAddCircle` embedded as a genuine compact multiflow. -/
@[expose]
noncomputable def unitAddCircleMultiflow : Multiflow UnitAddCircle :=
  ofFlow ⟨fun t x ↦ (t : UnitAddCircle) + x,
    (Continuous.add (QuotientAddGroup.continuous_mk.comp continuous_fst) continuous_snd),
    fun s t x ↦ by simp [add_assoc], fun x ↦ by simp⟩

lemma slice_unitAddCircleMultiflow (t : ℝ≥0) (x y : UnitAddCircle) :
    (x, y) ∈ unitAddCircleMultiflow t ↔ ((t : ℝ) : UnitAddCircle) + x = y :=
  Iff.rfl

/-- Truncated unit translation $\dot{x} = 1$ on $X = [-1, 1]$ as a genuine multiflow exhibiting
finite-time empty images. -/
@[expose]
def truncatedShiftMultiflow : Multiflow (Set.Icc (-1 : ℝ) 1) where
  carrier := {q : ℝ≥0 × Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 |
    (q.2.2 : ℝ) = (q.2.1 : ℝ) + (q.1 : ℝ)}
  isClosed' :=
    isClosed_eq
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).add
        (continuous_subtype_val.comp continuous_fst))
  slice_zero' := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, NNReal.coe_zero, add_zero, SetRel.mem_id, Subtype.ext_iff, eq_comm]
  slice_add' s t := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, NNReal.coe_add, SetRel.mem_comp]
    refine ⟨fun h ↦ ?_, fun ⟨z, hxz, hzy⟩ ↦ by linarith⟩
    have hxlo : (-1 : ℝ) ≤ (x : ℝ) + (s : ℝ) := by linarith [x.2.1, s.coe_nonneg]
    have hxhi : (x : ℝ) + (s : ℝ) ≤ 1 := by linarith [y.2.2, t.coe_nonneg, h]
    exact ⟨⟨(x : ℝ) + (s : ℝ), hxlo, hxhi⟩, rfl, by linarith⟩

/-- Membership characterization in `truncatedShiftMultiflow.carrier`. -/
@[simp, grind =]
lemma mem_truncatedShiftMultiflow_carrier (q : ℝ≥0 × Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :
    q ∈ truncatedShiftMultiflow.carrier ↔ (q.2.2 : ℝ) = (q.2.1 : ℝ) + (q.1 : ℝ) :=
  Iff.rfl

/-- Fixed-time slice membership characterization for `truncatedShiftMultiflow`. -/
lemma mem_truncatedShiftMultiflow_slice (t : ℝ≥0) (x y : Set.Icc (-1 : ℝ) 1) :
    (x, y) ∈ truncatedShiftMultiflow t ↔ (y : ℝ) = (x : ℝ) + (t : ℝ) :=
  Iff.rfl

/-- Concrete witness of empty-image persistence for `truncatedShiftMultiflow`: starting from $1$,
any time $t > 0$ produces an empty image. -/
theorem truncatedShiftMultiflow_empty_of_pos {t : ℝ≥0} (ht : 0 < t) :
    (truncatedShiftMultiflow t).image ({⟨1, by norm_num, by norm_num⟩} : Set (Set.Icc (-1 : ℝ) 1)) =
      ∅ := by
  ext y
  simp only [SetRel.mem_image, mem_singleton_iff, exists_eq_left, mem_slice_iff,
    truncatedShiftMultiflow, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro h
  have ht' : (0 : ℝ) < (t : ℝ) := ht
  linarith [y.2.2]

end Witnesses

end Multiflow

end PaperLib.Dynamics
