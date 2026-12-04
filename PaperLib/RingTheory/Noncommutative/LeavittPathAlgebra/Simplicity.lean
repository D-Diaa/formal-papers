module

public import PaperLib.Algebra.GraphAlgebra.OrderIdeal
public import PaperLib.Algebra.LeavittPathAlgebra.Basic.Paths
public import PaperLib.RingTheory.Noncommutative.LeavittPathAlgebra.PathBasis
public import Mathlib.RingTheory.SimpleRing.Basic

import PaperLib.RingTheory.Noncommutative.LeavittPathAlgebra.ExitlessIdeal
import TauCeti.RepresentationTheory.Quiver.FirstArrow

/-!
# The Abrams–Aranda Pino Simplicity Theorem, Carrier Bridges, Decidability, and Infinite Models

For a field `K` and a row-finite quiver `V` (`Quiver.IsRowFinite V`), this module completes the
simplicity characterization of Leavitt path algebras across both finite and infinite vertex sets,
establishes canonical `K`-algebra bridges across all Leavitt path algebra carriers, provides
`Decidable` instances for simplicity on finite quivers, and constructs an infinite-vertex
non-unital simple Leavitt path algebra:

1. **Minimal real-edge degree reduction and the Simplicity Theorem**:
   by induction on `HasRealEdgeDegLe`, every nonzero two-sided ideal of
   `NonUnitalLeavittPathAlgebra K V` over a nonempty row-finite quiver with trivial hereditary
   saturated subsets and `Quiver.EveryCycleHasExit V` equals `⊤`
   (`isSimpleRing_of_hereditarySaturated_and_everyCycleHasExit`). Combining with necessity from
   `ExitlessIdeal` gives both the `[Nonempty V]` set-theoretic criterion
   (`isSimpleRing_iff`) and the unconditional lattice criterion (`isSimpleRing_iff_isSimpleOrder`).
2. **Finite-vertex and `TauCeti` carrier bridges**:
   `cuntzKriegerIdeal_eq_tauCeti_leavittIdeal` identifies the Cuntz–Krieger ideals in
   `Quiver.LeavittPathAlgebra` and `TauCeti.leavittPathAlgebra`, yielding the canonical isomorphism
   `PaperLib.Quiver.LeavittPathAlgebra.algEquivTauCeti` and transporting the simplicity
   characterizations to `Quiver.LeavittPathAlgebra K V` and `TauCeti.leavittPathAlgebra K V`.
3. **Finite-quiver decidability and an infinite-vertex simple model**:
   on a finite quiver with decidable equality and `Fintype` hom-types, both hereditary-saturated
   triviality and `Quiver.EveryCycleHasExit V` admit `Decidable` instances
   (`decidableEveryCycleHasExit`, `PaperLib.Quiver.LeavittPathAlgebra.decidableIsSimpleRing`).
   Dually, the doubly infinite integer line quiver `PaperLib.Quiver.BidirectionalIntQuiver` has
   infinitely many vertices (`not_exists_two_sided_one`) yet satisfies
   `IsSimpleRing (NonUnitalLeavittPathAlgebra K BidirectionalIntQuiver)`. All results are proved
   under standard Lean axioms.

## Main declarations

* `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.HasRealEdgeDegLe`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.isSimpleRing_iff`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.isSimpleRing_iff_isSimpleOrder`, and
  `isSimpleRing_of_hereditarySaturated_and_everyCycleHasExit`.
* `PaperLib.RingEquiv.isSimpleRing`, `PaperLib.RingEquiv.isSimpleRing_iff`,
  `PaperLib.Quiver.cuntzKriegerIdeal_eq_tauCeti_leavittIdeal`,
  `PaperLib.Quiver.LeavittPathAlgebra.algEquivTauCeti`,
  `PaperLib.Quiver.LeavittPathAlgebra.isSimpleRing_iff`,
  `PaperLib.LeavittPathAlgebra.isSimpleRing_iff`.
* `PaperLib.Quiver.outPathsOfLength`, `PaperLib.Quiver.Path.hasExitBool`,
  `PaperLib.Quiver.decidableEveryCycleHasExit`,
  `PaperLib.Quiver.decidableForallHereditarySaturatedTrivial`,
  `PaperLib.Quiver.LeavittPathAlgebra.decidableIsSimpleRing`.
* `PaperLib.Quiver.BidirectionalIntQuiver`,
  `PaperLib.Quiver.BidirectionalIntQuiver.isSimpleRing`,
  `PaperLib.Quiver.BidirectionalIntQuiver.not_exists_two_sided_one`.

## References

* Gene D. Abrams and Gonzalo Aranda Pino, *The Leavitt path algebras of arbitrary graphs* (2008).
* Gene D. Abrams, Pere Ara, and Mercedes Siles Molina, *Leavitt Path Algebras*, Springer-Verlag,
  London (2017), doi:10.1007/978-1-4471-7344-1.
-/

public section

open scoped BigOperators

universe u v w

/-! ### 1. Ring-equivalence invariance of `IsSimpleRing` -/

namespace PaperLib.RingEquiv

/-- Transport `IsSimpleRing` forward along a ring equivalence. -/
theorem isSimpleRing {R S : Type*} [NonAssocRing R] [NonAssocRing S]
    (e : R ≃+* S) [IsSimpleRing R] : IsSimpleRing S := by
  have _ : Nontrivial R := IsSimpleRing.instNontrivial
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne R
  have _ : Nontrivial S := ⟨⟨e x₀, e y₀, fun h ↦ hxy₀ (e.injective h)⟩⟩
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ ?_
  let J : TwoSidedIdeal R := I.comap e
  rcases eq_bot_or_eq_top J with hbot | htop
  · left
    ext y
    rw [TwoSidedIdeal.mem_bot]
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy.symm ▸ I.zero_mem⟩
    have hpre : e.symm y ∈ J := by
      rw [TwoSidedIdeal.mem_comap, e.apply_symm_apply]
      exact hy
    rw [hbot, TwoSidedIdeal.mem_bot] at hpre
    calc y = e (e.symm y) := (e.apply_symm_apply y).symm
      _ = e 0 := by rw [hpre]
      _ = 0 := map_zero e
  · right
    ext y
    simp only [TwoSidedIdeal.mem_top, iff_true]
    have hpre : e.symm y ∈ J := by rw [htop]; trivial
    rw [TwoSidedIdeal.mem_comap, e.apply_symm_apply] at hpre
    exact hpre

/-- `IsSimpleRing` is invariant under ring equivalences of (possibly non-unital, non-associative)
rings. -/
theorem isSimpleRing_iff {R S : Type*} [NonAssocRing R] [NonAssocRing S]
    (e : R ≃+* S) : IsSimpleRing R ↔ IsSimpleRing S :=
  ⟨fun _ ↦ isSimpleRing e, fun _ ↦ isSimpleRing e.symm⟩

end PaperLib.RingEquiv

/-! ### 2. Minimal real-edge degree reduction and the Simplicity Theorem -/

namespace PaperLib.Quiver.NonUnitalLeavittPathAlgebra

open _root_.Quiver

section SimplicityTheorem

variable (K : Type w) [Field K] {V : Type u} [_root_.Quiver.{v} V]

/-- Predicate that `x : NonUnitalLeavittPathAlgebra K V` belongs to the `K`-span of normal-form
monomials `normalFormMonomial K α β = ghostPath K β * realPath K α` with `β.length ≤ d`. -/
@[expose] def HasRealEdgeDegLe (d : ℕ) (x : NonUnitalLeavittPathAlgebra K V) : Prop :=
  x ∈ Submodule.span K
    {z | ∃ (u v w : V) (α : Path u w) (β : Path v w), β.length ≤ d ∧ z = normalFormMonomial K α β}

/-- Definitional span characterization of `HasRealEdgeDegLe K d x`. -/
theorem hasRealEdgeDegLe_def (d : ℕ) (x : NonUnitalLeavittPathAlgebra K V) :
    HasRealEdgeDegLe K d x ↔
      x ∈ Submodule.span K
        {z | ∃ (u v w : V) (α : Path u w) (β : Path v w),
          β.length ≤ d ∧ z = normalFormMonomial K α β} := Iff.rfl

private theorem hasRealEdgeDegLe_mono {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
    {x : NonUnitalLeavittPathAlgebra K V} (hx : HasRealEdgeDegLe K d₁ x) :
    HasRealEdgeDegLe K d₂ x := by
  refine Submodule.span_mono ?_ hx
  rintro _ ⟨u, v, w, α, β, hβ, rfl⟩
  exact ⟨u, v, w, α, β, hβ.trans hle, rfl⟩

private theorem hasRealEdgeDegLe_zero_iff {x : NonUnitalLeavittPathAlgebra K V} :
    HasRealEdgeDegLe K 0 x ↔ x ∈ realPathSpan K V := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨u, v, w, α, β, hβ, rfl⟩ := h
      cases β with
      | nil =>
        rw [normalFormMonomial_def, ghostPath_nil, vertex_mul_realPath]
        exact realPath_mem_realPathSpan K α
      | cons β' e => simp at hβ
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
    | smul r _ _ ih => exact Submodule.smul_mem _ r ih
  · intro hx
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨⟨u, w, α⟩, rfl⟩ := h
      refine Submodule.subset_span ⟨u, w, w, α, .nil, le_rfl, ?_⟩
      simp [normalFormMonomial_def]
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
    | smul r _ _ ih => exact Submodule.smul_mem _ r ih

private theorem exists_hasRealEdgeDegLe (x : NonUnitalLeavittPathAlgebra K V) :
    ∃ d : ℕ, HasRealEdgeDegLe K d x := by
  have htop : x ∈ Submodule.span K (normalFormSet K V) := by
    rw [span_normalFormSet_eq_top]; trivial
  induction htop using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, v, w, α, β, rfl⟩ := h
    exact ⟨β.length, Submodule.subset_span ⟨u, v, w, α, β, le_rfl, rfl⟩⟩
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨d₁, hd₁⟩ := ih₁; obtain ⟨d₂, hd₂⟩ := ih₂
    exact ⟨max d₁ d₂, Submodule.add_mem _
      (hasRealEdgeDegLe_mono K (le_max_left _ _) hd₁)
      (hasRealEdgeDegLe_mono K (le_max_right _ _) hd₂)⟩
  | smul r _ _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d, Submodule.smul_mem _ r hd⟩

private theorem arrow_mul_mem_realPathSpan {u y : V} (e : u ⟶ y)
    {β : NonUnitalLeavittPathAlgebra K V} (hβ : β ∈ realPathSpan K V) :
    arrow K e * β ∈ realPathSpan K V := by
  induction hβ using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨a, b, p⟩, rfl⟩ := h
    dsimp only
    by_cases hbu : b = u
    · subst hbu
      rw [← realPath_cons]
      exact realPath_mem_realPathSpan K (p.cons e)
    · rw [← arrow_mul_vertex K e, ← vertex_mul_realPath K p, mul_assoc,
        ← mul_assoc (vertex K u), vertex_mul_of_ne K (Ne.symm hbu), zero_mul, mul_zero]
      exact Submodule.zero_mem _
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul r _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih

private theorem vertex_mul_mem_realPathSpan (v : V)
    {β : NonUnitalLeavittPathAlgebra K V} (hβ : β ∈ realPathSpan K V) :
    vertex K v * β ∈ realPathSpan K V := by
  induction hβ using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨a, b, p⟩, rfl⟩ := h
    dsimp only
    by_cases hvb : v = b
    · subst hvb; rw [vertex_mul_realPath]; exact realPath_mem_realPathSpan K p
    · rw [← vertex_mul_realPath K p, ← mul_assoc, vertex_mul_of_ne K hvb, zero_mul]
      exact Submodule.zero_mem _
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul r _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih

private theorem exists_first_arrow_decomp {d' : ℕ} {α : NonUnitalLeavittPathAlgebra K V}
    (hα : HasRealEdgeDegLe K (d' + 1) α) :
    ∃ (E_fin : Finset (_root_.Quiver.Total V))
      (coeff : _root_.Quiver.Total V → NonUnitalLeavittPathAlgebra K V)
      (β : NonUnitalLeavittPathAlgebra K V),
      β ∈ realPathSpan K V ∧
      (∀ η ∈ E_fin, HasRealEdgeDegLe K d' (coeff η) ∧ vertex K η.right * coeff η = coeff η) ∧
      α = (∑ η ∈ E_fin, ghostArrow K η.hom * coeff η) + β := by
  classical
  induction hα using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, v, w, p, q, hq, rfl⟩ := h
    cases hq_sp : TauCeti.pathFirstArrowEquiv v w q with
    | inl hnil_eq =>
      obtain ⟨rfl⟩ := hnil_eq
      have hnil : q = .nil := by
        simpa [hq_sp] using ((TauCeti.pathFirstArrowEquiv v v).symm_apply_apply q).symm
      subst hnil
      refine ⟨∅, fun _ ↦ 0, realPath K p, realPath_mem_realPathSpan K p,
        fun _ h ↦ False.elim (Finset.notMem_empty _ h), ?_⟩
      simp [normalFormMonomial_def]
    | inr yq =>
      obtain ⟨y, e, q'⟩ := yq
      have hq_d : q = e.toPath.comp q' := by
        simpa [hq_sp] using ((TauCeti.pathFirstArrowEquiv v w).symm_apply_apply q).symm
      have hq'_le : q'.length ≤ d' := by
        rw [hq_d, Path.length_comp, Path.length_toPath] at hq; omega
      let η₀ : _root_.Quiver.Total V := ⟨v, y, e⟩
      refine ⟨{η₀}, fun η ↦ if η = η₀ then normalFormMonomial K p q' else 0, 0,
        Submodule.zero_mem _, fun η hη ↦ ?_, ?_⟩
      · obtain rfl := Finset.mem_singleton.mp hη
        dsimp only
        rw [ite_eq_left rfl]
        refine ⟨Submodule.subset_span ⟨u, y, w, p, q', hq'_le, rfl⟩, ?_⟩
        dsimp only [η₀]
        rw [normalFormMonomial_def, ← mul_assoc, vertex_mul_ghostPath]
      · simp only [Finset.sum_singleton, ite_true, add_zero, η₀, normalFormMonomial_def,
          hq_d, ghostPath_comp, ghostPath_toPath, mul_assoc]
  | zero =>
    exact ⟨∅, fun _ ↦ 0, 0, Submodule.zero_mem _,
      fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨E₁, c₁, β₁, hβ₁, hc₁, rfl⟩ := ih₁
    obtain ⟨E₂, c₂, β₂, hβ₂, hc₂, rfl⟩ := ih₂
    refine ⟨E₁ ∪ E₂,
      fun η ↦ (if η ∈ E₁ then c₁ η else 0) + (if η ∈ E₂ then c₂ η else 0),
      β₁ + β₂, Submodule.add_mem _ hβ₁ hβ₂, fun η _ ↦ ?_, ?_⟩
    · constructor
      · refine Submodule.add_mem _ ?_ ?_
        · split_ifs with h1
          exacts [(hc₁ η h1).1, Submodule.zero_mem _]
        · split_ifs with h2
          exacts [(hc₂ η h2).1, Submodule.zero_mem _]
      · rw [mul_add]
        congr 1
        · split_ifs with h1
          exacts [(hc₁ η h1).2, mul_zero _]
        · split_ifs with h2
          exacts [(hc₂ η h2).2, mul_zero _]
    · have hsum1 : ∑ η ∈ E₁ ∪ E₂, ghostArrow K η.hom * (if η ∈ E₁ then c₁ η else 0) =
          ∑ η ∈ E₁, ghostArrow K η.hom * c₁ η := by
        rw [← Finset.sum_subset Finset.subset_union_left]
        · exact Finset.sum_congr rfl fun η hη ↦ by rw [ite_eq_left hη]
        · intro η _ hnot; rw [ite_eq_right hnot, mul_zero]
      have hsum2 : ∑ η ∈ E₁ ∪ E₂, ghostArrow K η.hom * (if η ∈ E₂ then c₂ η else 0) =
          ∑ η ∈ E₂, ghostArrow K η.hom * c₂ η := by
        rw [← Finset.sum_subset Finset.subset_union_right]
        · exact Finset.sum_congr rfl fun η hη ↦ by rw [ite_eq_left hη]
        · intro η _ hnot; rw [ite_eq_right hnot, mul_zero]
      have hdist : ∑ η ∈ E₁ ∪ E₂,
          ghostArrow K η.hom * ((if η ∈ E₁ then c₁ η else 0) + (if η ∈ E₂ then c₂ η else 0)) =
          (∑ η ∈ E₁, ghostArrow K η.hom * c₁ η) + (∑ η ∈ E₂, ghostArrow K η.hom * c₂ η) := by
        simp_rw [mul_add, Finset.sum_add_distrib, hsum1, hsum2]
      rw [hdist]; abel
  | smul r _ _ ih =>
    obtain ⟨E₁, c₁, β₁, hβ₁, hc₁, rfl⟩ := ih
    refine ⟨E₁, fun η ↦ r • c₁ η, r • β₁, Submodule.smul_mem _ r hβ₁,
      fun η hη ↦ ⟨Submodule.smul_mem _ r (hc₁ η hη).1,
        by rw [mul_smul_comm, (hc₁ η hη).2]⟩, ?_⟩
    rw [smul_add, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun η _ ↦ (mul_smul_comm r _ _).symm

private noncomputable def starTotalFinset [DecidableEq (_root_.Quiver.Total V)]
    (hrow : IsRowFinite V) (v : V) : Finset (_root_.Quiver.Total V) :=
  let hv : Fintype (Star v) := @Fintype.ofFinite (Star v) (hrow v)
  (@Finset.univ (Star v) hv).image fun x ↦ ⟨v, x.1, x.2⟩

private theorem fst_eq_of_mem_starTotalFinset [DecidableEq (_root_.Quiver.Total V)]
    (hrow : IsRowFinite V) {v : V} {η : _root_.Quiver.Total V}
    (hη : η ∈ starTotalFinset hrow v) :
    η.left = v := by
  dsimp only [starTotalFinset] at hη
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hη
  rfl

private theorem mem_starTotalFinset [DecidableEq (_root_.Quiver.Total V)] (hrow : IsRowFinite V)
    {u y : V} (e : u ⟶ y) : (⟨u, y, e⟩ : _root_.Quiver.Total V) ∈ starTotalFinset hrow u := by
  dsimp only [starTotalFinset]
  let hv : Fintype (Star u) := @Fintype.ofFinite (Star u) (hrow u)
  exact Finset.mem_image.mpr ⟨⟨y, e⟩, @Finset.mem_univ (Star u) hv ⟨y, e⟩, rfl⟩

private theorem sum_starTotalFinset_eq_vertex_mul [DecidableEq (_root_.Quiver.Total V)]
    (hrow : IsRowFinite V) {v : V} (hv_reg : IsRegularVertex v)
    (β : NonUnitalLeavittPathAlgebra K V) :
    ∑ η ∈ starTotalFinset hrow v, ghostArrow K η.hom * arrow K η.hom * β = vertex K v * β := by
  dsimp only [starTotalFinset]
  let _ : Fintype (Star v) := @Fintype.ofFinite (Star v) (hrow v)
  rw [Finset.sum_image fun x₁ _ x₂ _ h ↦ by
    rcases x₁ with ⟨w₁, e₁⟩; rcases x₂ with ⟨w₂, e₂⟩
    injection h with _ hw he
    subst hw; obtain rfl := eq_of_heq he; rfl]
  rw [vertex_eq_sum_star K hv_reg, Finset.sum_mul]

private theorem not_exists_min_pos_realEdgeDeg (hrow : IsRowFinite V)
    (hHS : ∀ H : Set V, IsHereditarySaturated H → H = ∅ ∨ H = Set.univ)
    (hL : EveryCycleHasExit V) {J : TwoSidedIdeal (NonUnitalLeavittPathAlgebra K V)}
    (hJ_top : J ≠ ⊤) {d' : ℕ}
    (hmin : ∀ m < d' + 1, ∀ y ∈ J, HasRealEdgeDegLe K m y → y = 0)
    {α : NonUnitalLeavittPathAlgebra K V} (hαJ : α ∈ J)
    (hα_deg : HasRealEdgeDegLe K (d' + 1) α) : α = 0 := by
  classical
  obtain ⟨E_fin, coeff, β, hβ_real, hcoeff, hα_decomp⟩ := exists_first_arrow_decomp K hα_deg
  have hsink_zero : ∀ v : V, TauCeti.Quiver.IsSink v → vertex K v * β = 0 := by
    intro v hv_sink
    have hv_sum : vertex K v * (∑ η ∈ E_fin, ghostArrow K η.hom * coeff η) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun η hη ↦ ?_
      rcases η with ⟨u, y, e⟩
      rw [← mul_assoc]
      by_cases hvu : v = u
      · subst hvu; exact False.elim ((not_isSink_iff_nonempty_star.mpr ⟨⟨y, e⟩⟩) hv_sink)
      · rw [← vertex_mul_ghostArrow K e, ← mul_assoc, vertex_mul_of_ne K hvu, zero_mul, zero_mul]
    have hv_α : vertex K v * α = vertex K v * β := by
      rw [hα_decomp, mul_add, hv_sum, zero_add]
    have hvβ_J : vertex K v * β ∈ J := hv_α ▸ J.mul_mem_left _ _ hαJ
    by_contra hne
    exact hJ_top (eq_top_of_mem_realPathSpan K hHS hL hvβ_J
      (vertex_mul_mem_realPathSpan K v hβ_real) hne)
  have harrow_α : ∀ η₀ : _root_.Quiver.Total V,
      arrow K η₀.hom * α = (if η₀ ∈ E_fin then coeff η₀ else 0) + arrow K η₀.hom * β := by
    intro ⟨u₀, y₀, e₀⟩
    rw [hα_decomp, mul_add, Finset.mul_sum]
    congr 1
    by_cases hmem : (⟨u₀, y₀, e₀⟩ : _root_.Quiver.Total V) ∈ E_fin
    · rw [ite_eq_left hmem, Finset.sum_eq_single ⟨u₀, y₀, e₀⟩]
      · rw [← mul_assoc, arrow_mul_ghostArrow_self, (hcoeff ⟨u₀, y₀, e₀⟩ hmem).2]
      · rintro ⟨u, y, e⟩ _ hne
        rw [← mul_assoc]
        by_cases hu : u₀ = u
        · subst hu
          have hstar : (⟨y₀, e₀⟩ : Star u₀) ≠ ⟨y, e⟩ := fun hs ↦ hne (by
            obtain ⟨rfl, he⟩ := Sigma.mk.inj hs; obtain rfl := eq_of_heq he; rfl)
          rw [arrow_mul_ghostArrow_of_star_ne K e₀ e hstar, zero_mul]
        · rw [arrow_mul_ghostArrow_of_source_ne K e₀ e hu, zero_mul]
      · exact fun hnot ↦ False.elim (hnot hmem)
    · rw [ite_eq_right hmem]
      refine Finset.sum_eq_zero fun ⟨u, y, e⟩ hη ↦ ?_
      have hne : (⟨u, y, e⟩ : _root_.Quiver.Total V) ≠ ⟨u₀, y₀, e₀⟩ := fun h ↦ hmem (h ▸ hη)
      rw [← mul_assoc]
      by_cases hu : u₀ = u
      · subst hu
        have hstar : (⟨y₀, e₀⟩ : Star u₀) ≠ ⟨y, e⟩ := fun hs ↦ hne (by
          obtain ⟨rfl, he⟩ := Sigma.mk.inj hs; obtain rfl := eq_of_heq he; rfl)
        rw [arrow_mul_ghostArrow_of_star_ne K e₀ e hstar, zero_mul]
      · rw [arrow_mul_ghostArrow_of_source_ne K e₀ e hu, zero_mul]
  have hcase1 : ∀ η ∈ E_fin,
      ghostArrow K η.hom * coeff η = -(ghostArrow K η.hom * arrow K η.hom * β) := by
    intro η hη
    have hJ_mem : coeff η + arrow K η.hom * β ∈ J := by
      have h := harrow_α η
      rw [ite_eq_left hη] at h
      exact h ▸ J.mul_mem_left _ _ hαJ
    have hdeg_le : HasRealEdgeDegLe K d' (coeff η + arrow K η.hom * β) :=
      Submodule.add_mem _ (hcoeff η hη).1
        (hasRealEdgeDegLe_mono K (Nat.zero_le d')
          ((hasRealEdgeDegLe_zero_iff K).mpr (arrow_mul_mem_realPathSpan K η.hom hβ_real)))
    have heq : coeff η = -(arrow K η.hom * β) :=
      eq_neg_of_add_eq_zero_left (hmin d' (by omega) _ hJ_mem hdeg_le)
    rw [heq, mul_neg, mul_assoc]
  have hcase2 : ∀ η : _root_.Quiver.Total V, η ∉ E_fin →
      ghostArrow K η.hom * arrow K η.hom * β = 0 := by
    intro η hη
    have hJ_mem : arrow K η.hom * β ∈ J := by
      have h := harrow_α η
      rw [ite_eq_right hη, zero_add] at h
      exact h ▸ J.mul_mem_left _ _ hαJ
    have he_zero : arrow K η.hom * β = 0 := by
      by_contra hne
      exact hJ_top (eq_top_of_mem_realPathSpan K hHS hL hJ_mem
        (arrow_mul_mem_realPathSpan K η.hom hβ_real) hne)
    rw [mul_assoc, he_zero, mul_zero]
  obtain ⟨S₂, hS₂⟩ := exists_finset_sum_vertex_mul_eq_self K ({β} : Finset _)
  let S₂' := S₂.filter fun v ↦ ¬ TauCeti.Quiver.IsSink v
  have hS₂_β : (∑ v ∈ S₂, vertex K v) * β = β := (hS₂ β (Finset.mem_singleton_self β)).1
  have hS₂'_β : (∑ v ∈ S₂', vertex K v) * β = β :=
    calc (∑ v ∈ S₂', vertex K v) * β
      _ = ∑ v ∈ S₂', vertex K v * β := Finset.sum_mul S₂' (fun v ↦ vertex K v) β
      _ = ∑ v ∈ S₂, vertex K v * β :=
        Finset.sum_subset (Finset.filter_subset (fun v ↦ ¬ TauCeti.Quiver.IsSink v) S₂)
          fun v hv hnot ↦ hsink_zero v (by
            by_contra hns; exact hnot (Finset.mem_filter.mpr ⟨hv, hns⟩))
      _ = (∑ v ∈ S₂, vertex K v) * β := (Finset.sum_mul S₂ (fun v ↦ vertex K v) β).symm
      _ = β := hS₂_β
  let S := (E_fin.image fun η ↦ η.left) ∪ S₂'
  have hS_β : (∑ v ∈ S, vertex K v) * β = β :=
    sum_vertex_mul_eq_self_of_subset K hS₂'_β Finset.subset_union_right
  have hS_reg : ∀ v ∈ S, IsRegularVertex v := fun v hv ↦ by
    rw [hrow.isRegularVertex_iff_not_isSink]
    rcases Finset.mem_union.mp hv with h1 | h2
    · obtain ⟨⟨u, y, e⟩, -, rfl⟩ := Finset.mem_image.mp h1
      exact not_isSink_iff_nonempty_star.mpr ⟨⟨y, e⟩⟩
    · exact (Finset.mem_filter.mp h2).2
  have hβ_sum : β = ∑ η ∈ E_fin, ghostArrow K η.hom * arrow K η.hom * β := by
    have hsub : E_fin ⊆ S.biUnion (starTotalFinset hrow) := fun ⟨u, y, e⟩ hη ↦
      Finset.mem_biUnion.mpr ⟨u, Finset.subset_union_left (Finset.mem_image_of_mem _ hη),
        mem_starTotalFinset hrow e⟩
    calc β
      _ = (∑ v ∈ S, vertex K v) * β := hS_β.symm
      _ = ∑ v ∈ S, vertex K v * β := Finset.sum_mul S (fun v ↦ vertex K v) β
      _ = ∑ v ∈ S, ∑ η ∈ starTotalFinset hrow v, ghostArrow K η.hom * arrow K η.hom * β :=
        Finset.sum_congr rfl fun v hv ↦
          (sum_starTotalFinset_eq_vertex_mul K hrow (hS_reg v hv) β).symm
      _ = ∑ η ∈ S.biUnion (starTotalFinset hrow), ghostArrow K η.hom * arrow K η.hom * β :=
        (Finset.sum_biUnion fun v₁ _ v₂ _ hne s hs₁ hs₂ η hη ↦
          False.elim (hne ((fst_eq_of_mem_starTotalFinset hrow (hs₁ hη)).symm.trans
            (fst_eq_of_mem_starTotalFinset hrow (hs₂ hη))))).symm
      _ = ∑ η ∈ E_fin, ghostArrow K η.hom * arrow K η.hom * β :=
        (Finset.sum_subset hsub fun η _ hnot ↦ hcase2 η hnot).symm
  rw [hα_decomp, show ∑ η ∈ E_fin, ghostArrow K η.hom * coeff η = -β by
    rw [hβ_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun η hη ↦ hcase1 η hη, neg_add_cancel]

/-- **Sufficiency of the Simplicity Conditions**: over a field `K`, if `V` is a nonempty
row-finite quiver whose only hereditary saturated subsets are `∅` and `Set.univ` and in which every
cycle has an exit (`EveryCycleHasExit V`), then `NonUnitalLeavittPathAlgebra K V` is a simple
ring. -/
theorem isSimpleRing_of_hereditarySaturated_and_everyCycleHasExit [Nonempty V]
    (hrow : IsRowFinite V)
    (hHS : ∀ H : Set V, IsHereditarySaturated H → H = ∅ ∨ H = Set.univ)
    (hL : EveryCycleHasExit V) :
    IsSimpleRing (NonUnitalLeavittPathAlgebra K V) := by
  classical
  refine IsSimpleRing.of_eq_bot_or_eq_top fun J ↦ ?_
  by_cases hJ_bot : J = ⊥
  · exact Or.inl hJ_bot
  · right
    by_contra hJ_top
    have hex_ne : ∃ x ∈ J, x ≠ 0 := by
      by_contra hall; push Not at hall
      refine hJ_bot (by
        ext x; rw [TwoSidedIdeal.mem_bot]
        exact ⟨hall x, fun h ↦ h.symm ▸ J.zero_mem⟩)
    obtain ⟨x₀, hx₀J, hx₀_ne⟩ := hex_ne
    obtain ⟨d₀, hd₀⟩ := exists_hasRealEdgeDegLe K x₀
    let P : ℕ → Prop := fun d ↦ ∃ x ∈ J, x ≠ 0 ∧ HasRealEdgeDegLe K d x
    have hP₀ : ∃ d, P d := ⟨d₀, x₀, hx₀J, hx₀_ne, hd₀⟩
    let d := Nat.find hP₀
    obtain ⟨α, hαJ, hα_ne, hα_deg⟩ : P d := Nat.find_spec hP₀
    have hmin : ∀ m < d, ∀ y ∈ J, HasRealEdgeDegLe K m y → y = 0 := by
      intro m hm y hyJ hy_deg
      by_contra hy_ne
      exact Nat.find_min hP₀ hm ⟨y, hyJ, hy_ne, hy_deg⟩
    rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
    · have hreal : α ∈ realPathSpan K V := (hasRealEdgeDegLe_zero_iff K).mp (hd0 ▸ hα_deg)
      exact hJ_top (eq_top_of_mem_realPathSpan K hHS hL hαJ hreal hα_ne)
    · obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hd_pos)
      have hmin' : ∀ m < d' + 1, ∀ y ∈ J, HasRealEdgeDegLe K m y → y = 0 :=
        fun m hm ↦ hmin m (by omega)
      have hα_deg' : HasRealEdgeDegLe K (d' + 1) α := by
        change HasRealEdgeDegLe K (Nat.find hP₀) α at hα_deg
        change Nat.find hP₀ = d' + 1 at hd'
        rwa [← hd']
      exact hα_ne (not_exists_min_pos_realEdgeDeg K hrow hHS hL hJ_top hmin' hαJ hα_deg')

/-- **Abrams–Aranda Pino Simplicity Theorem (nonempty set-theoretic formulation)**: for any field
`K` and any nonempty row-finite quiver `V`, `NonUnitalLeavittPathAlgebra K V` is a simple ring if
and only if the only hereditary and saturated subsets of `V` are `∅` and `Set.univ`, and every
cycle in `V` has an exit (`EveryCycleHasExit V`). -/
theorem isSimpleRing_iff [Nonempty V] (hrow : IsRowFinite V) :
    IsSimpleRing (NonUnitalLeavittPathAlgebra K V) ↔
      (∀ H : Set V, IsHereditarySaturated H → H = ∅ ∨ H = Set.univ) ∧
        EveryCycleHasExit V :=
  ⟨fun _ ↦ ⟨(isHereditarySaturated_eq_empty_or_univ_of_isSimpleRing K hrow).2,
    everyCycleHasExit_of_isSimpleRing K⟩,
   fun ⟨hHS, hL⟩ ↦ isSimpleRing_of_hereditarySaturated_and_everyCycleHasExit K hrow hHS hL⟩

/-- **Abrams–Aranda Pino Simplicity Theorem (unconditional lattice formulation)**: for any field `K`
and **any** row-finite quiver `V` (including `V = Empty`), `NonUnitalLeavittPathAlgebra K V` is a
simple ring if and only if `HereditarySaturatedSet V` is a simple order (`⊥ ≠ ⊤` and every element
is `⊥` or `⊤`) and `EveryCycleHasExit V`. -/
theorem isSimpleRing_iff_isSimpleOrder (hrow : IsRowFinite V) :
    IsSimpleRing (NonUnitalLeavittPathAlgebra K V) ↔
      IsSimpleOrder (HereditarySaturatedSet V) ∧ EveryCycleHasExit V := by
  constructor
  · intro _
    obtain ⟨hne, hHS⟩ := isHereditarySaturated_eq_empty_or_univ_of_isSimpleRing K hrow
    have hbot_ne_top : (⊥ : HereditarySaturatedSet V) ≠ ⊤ := by
      obtain ⟨v₀⟩ := hne
      intro heq
      have hmem : v₀ ∈ (⊤ : HereditarySaturatedSet V) := trivial
      rw [← heq] at hmem
      exact hmem
    have _ : Nontrivial (HereditarySaturatedSet V) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
    refine ⟨⟨fun H ↦ ?_⟩, everyCycleHasExit_of_isSimpleRing K⟩
    rcases hHS (H : Set V) H.2 with hemp | huniv
    · left; ext v; change v ∈ (H : Set V) ↔ False; rw [hemp]; simp
    · right; ext v; change v ∈ (H : Set V) ↔ True; rw [huniv]; simp
  · rintro ⟨_, hL⟩
    have hbot_ne_top : (⊥ : HereditarySaturatedSet V) ≠ ⊤ := bot_ne_top
    have _ : Nonempty V := by
      by_contra hempty
      have _ : IsEmpty V := not_nonempty_iff.mp hempty
      apply hbot_ne_top
      ext v; exact isEmptyElim v
    refine isSimpleRing_of_hereditarySaturated_and_everyCycleHasExit K hrow (fun H hH ↦ ?_) hL
    rcases eq_bot_or_eq_top (HereditarySaturatedSet.ofSet H hH) with hbot | htop
    · left; exact congrArg SetLike.coe hbot
    · right; exact congrArg SetLike.coe htop

end SimplicityTheorem

end PaperLib.Quiver.NonUnitalLeavittPathAlgebra

/-! ### 3. Carrier bridges to `Quiver.LeavittPathAlgebra` and `TauCeti.leavittPathAlgebra` -/

namespace PaperLib.Quiver

open _root_.Quiver

section CarrierBridges

variable (k : Type w) [CommRing k] (V : Type u) [_root_.Quiver.{v} V]

/-- The relator sets `Quiver.cuntzKriegerRelatorSet k V` and `TauCeti.ckRelatorSet k V` in
`TauCeti.pathAlgebra k (Symmetrify V)` coincide identically. -/
theorem cuntzKriegerRelatorSet_eq_tauCeti_ckRelatorSet :
    cuntzKriegerRelatorSet k V = TauCeti.ckRelatorSet k V := by
  ext r
  rw [mem_cuntzKriegerRelatorSet_iff, TauCeti.mem_ckRelatorSet_iff]
  constructor
  · rintro (⟨u, v, e, rfl⟩ | ⟨u, v₁, v₂, e, f, hne, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact Or.inl ⟨u, v, e, (TauCeti.ckOneDiagRelator_def k e).symm⟩
    · refine Or.inr (Or.inl ⟨u, v₁, v₂, e, f, hne, ?_⟩)
      rw [TauCeti.ckOneOffDiagRelator_def, TauCeti.doubledRealArrow_def,
        TauCeti.doubledGhostArrow_def]
    · have _ : Finite (Star u) := hu.2
      let _ := Fintype.ofFinite (Star u)
      refine Or.inr (Or.inr ⟨u, hu, ?_⟩)
      rw [finsum_eq_sum_of_fintype, TauCeti.ckTwoRelator_eq_sub_sum]
  · rintro (⟨u, v, e, rfl⟩ | ⟨u, v₁, v₂, e, f, hne, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact Or.inl ⟨u, v, e, TauCeti.ckOneDiagRelator_def k e⟩
    · refine Or.inr (Or.inl ⟨u, v₁, v₂, e, f, hne, ?_⟩)
      rw [TauCeti.ckOneOffDiagRelator_def, TauCeti.doubledRealArrow_def,
        TauCeti.doubledGhostArrow_def]
    · have _ : Finite (Star u) := hu.2
      let _ := Fintype.ofFinite (Star u)
      refine Or.inr (Or.inr ⟨u, hu, ?_⟩)
      rw [finsum_eq_sum_of_fintype, TauCeti.ckTwoRelator_eq_sub_sum]

/-- The Cuntz–Krieger two-sided ideals `Quiver.cuntzKriegerIdeal k V` and
`TauCeti.leavittIdeal k V` coincide identically. -/
theorem cuntzKriegerIdeal_eq_tauCeti_leavittIdeal :
    cuntzKriegerIdeal k V = TauCeti.leavittIdeal k V := by
  rw [cuntzKriegerIdeal_eq_span, TauCeti.leavittIdeal_def,
    cuntzKriegerRelatorSet_eq_tauCeti_ckRelatorSet]

namespace LeavittPathAlgebra

/-- Canonical `k`-algebra isomorphism between `Quiver.LeavittPathAlgebra k V` and
`TauCeti.leavittPathAlgebra k V` for any quiver `V` with `[Finite V]`. -/
noncomputable def algEquivTauCeti [Finite V] :
    _root_.Quiver.LeavittPathAlgebra k V ≃ₐ[k] TauCeti.leavittPathAlgebra k V := by
  have hideal : (cuntzKriegerIdeal k V).asIdeal = (TauCeti.leavittIdeal k V).asIdeal :=
    congrArg TwoSidedIdeal.asIdeal (cuntzKriegerIdeal_eq_tauCeti_leavittIdeal k V)
  let fwd : _root_.Quiver.LeavittPathAlgebra k V →ₐ[k] TauCeti.leavittPathAlgebra k V :=
    Ideal.Quotient.liftₐ (cuntzKriegerIdeal k V).asIdeal
      (Ideal.Quotient.mkₐ k (TauCeti.leavittIdeal k V).asIdeal) fun a ha ↦ by
        rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, ← hideal]
        exact ha
  let bwd : TauCeti.leavittPathAlgebra k V →ₐ[k] _root_.Quiver.LeavittPathAlgebra k V :=
    Ideal.Quotient.liftₐ (TauCeti.leavittIdeal k V).asIdeal
      (Ideal.Quotient.mkₐ k (cuntzKriegerIdeal k V).asIdeal) fun a ha ↦ by
        rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, hideal]
        exact ha
  exact AlgEquiv.ofAlgHom fwd bwd
    (Ideal.Quotient.algHom_ext _ (AlgHom.ext fun _ ↦ rfl))
    (Ideal.Quotient.algHom_ext _ (AlgHom.ext fun _ ↦ rfl))

@[simp] theorem algEquivTauCeti_vertex [Finite V] (u : V) :
    algEquivTauCeti k V (_root_.Quiver.LeavittPathAlgebra.vertex k u) =
      TauCeti.LeavittPathAlgebra.vertex k u := by
  rw [_root_.Quiver.LeavittPathAlgebra.vertex_def, TauCeti.LeavittPathAlgebra.vertex_def,
    _root_.Quiver.LeavittPathAlgebra.mkAlgHom_apply, TauCeti.LeavittPathAlgebra.mk_apply]
  rfl

@[simp] theorem algEquivTauCeti_arrow [Finite V] {u v : V} (e : u ⟶ v) :
    algEquivTauCeti k V (_root_.Quiver.LeavittPathAlgebra.arrow k e) =
      TauCeti.LeavittPathAlgebra.realArrow k e := by
  rw [_root_.Quiver.LeavittPathAlgebra.arrow_def, TauCeti.LeavittPathAlgebra.realArrow_def,
    _root_.Quiver.LeavittPathAlgebra.mkAlgHom_apply, TauCeti.LeavittPathAlgebra.mk_apply,
    TauCeti.doubledRealArrow_def]
  rfl

@[simp] theorem algEquivTauCeti_ghostArrow [Finite V] {u v : V} (e : u ⟶ v) :
    algEquivTauCeti k V (_root_.Quiver.LeavittPathAlgebra.ghostArrow k e) =
      TauCeti.LeavittPathAlgebra.ghostArrow k e := by
  rw [_root_.Quiver.LeavittPathAlgebra.ghostArrow_def, TauCeti.LeavittPathAlgebra.ghostArrow_def,
    _root_.Quiver.LeavittPathAlgebra.mkAlgHom_apply, TauCeti.LeavittPathAlgebra.mk_apply,
    TauCeti.doubledGhostArrow_def]
  rfl

/-- **Simplicity Characterization for `Quiver.LeavittPathAlgebra K V`** (`[Finite V]`,
`[Nonempty V]`): `LeavittPathAlgebra K V` is simple iff the only hereditary saturated subsets of
`V` are `∅` and `Set.univ` and `EveryCycleHasExit V`. -/
theorem isSimpleRing_iff (K : Type w) [Field K] {V : Type u} [_root_.Quiver.{v} V] [Finite V]
    [Nonempty V] (hrow : IsRowFinite V) :
    IsSimpleRing (_root_.Quiver.LeavittPathAlgebra K V) ↔
      (∀ H : Set V, IsHereditarySaturated H → H = ∅ ∨ H = Set.univ) ∧
        EveryCycleHasExit V := by
  have heq := (NonUnitalLeavittPathAlgebra.algEquivLeavittPathAlgebra K V).symm.toRingEquiv
  exact (PaperLib.RingEquiv.isSimpleRing_iff heq).trans
    (NonUnitalLeavittPathAlgebra.isSimpleRing_iff K hrow)

/-- **Unconditional Lattice Simplicity Characterization for `Quiver.LeavittPathAlgebra K V`**
(`[Finite V]`, including `V = Empty`). -/
theorem isSimpleRing_iff_isSimpleOrder (K : Type w) [Field K] {V : Type u} [_root_.Quiver.{v} V]
    [Finite V] (hrow : IsRowFinite V) :
    IsSimpleRing (_root_.Quiver.LeavittPathAlgebra K V) ↔
      IsSimpleOrder (HereditarySaturatedSet V) ∧ EveryCycleHasExit V := by
  have heq := (NonUnitalLeavittPathAlgebra.algEquivLeavittPathAlgebra K V).symm.toRingEquiv
  exact (PaperLib.RingEquiv.isSimpleRing_iff heq).trans
    (NonUnitalLeavittPathAlgebra.isSimpleRing_iff_isSimpleOrder K hrow)

end LeavittPathAlgebra

end CarrierBridges

end PaperLib.Quiver

namespace PaperLib.LeavittPathAlgebra

/-- **Simplicity Characterization for `TauCeti.leavittPathAlgebra K V`** (`[Finite V]`,
`[Nonempty V]`). -/
theorem isSimpleRing_iff (K : Type w) [Field K] {V : Type u}
    [_root_.Quiver.{v} V] [Finite V] [Nonempty V] (hrow : _root_.Quiver.IsRowFinite V) :
    IsSimpleRing (TauCeti.leavittPathAlgebra K V) ↔
      (∀ H : Set V, _root_.Quiver.IsHereditarySaturated H → H = ∅ ∨ H = Set.univ) ∧
        _root_.Quiver.EveryCycleHasExit V :=
  (PaperLib.RingEquiv.isSimpleRing_iff
    (PaperLib.Quiver.LeavittPathAlgebra.algEquivTauCeti K V).symm.toRingEquiv).trans
    (PaperLib.Quiver.LeavittPathAlgebra.isSimpleRing_iff K hrow)

/-- **Unconditional Lattice Simplicity Characterization for `TauCeti.leavittPathAlgebra K V`**
(`[Finite V]`, including `V = Empty`). -/
theorem isSimpleRing_iff_isSimpleOrder (K : Type w) [Field K]
    {V : Type u} [_root_.Quiver.{v} V] [Finite V] (hrow : _root_.Quiver.IsRowFinite V) :
    IsSimpleRing (TauCeti.leavittPathAlgebra K V) ↔
      IsSimpleOrder (_root_.Quiver.HereditarySaturatedSet V) ∧
        _root_.Quiver.EveryCycleHasExit V :=
  (PaperLib.RingEquiv.isSimpleRing_iff
    (PaperLib.Quiver.LeavittPathAlgebra.algEquivTauCeti K V).symm.toRingEquiv).trans
    (PaperLib.Quiver.LeavittPathAlgebra.isSimpleRing_iff_isSimpleOrder K hrow)

end PaperLib.LeavittPathAlgebra

/-! ### 4. Computable decidability on finite quivers and an infinite-vertex simple model -/

namespace PaperLib.Quiver

open _root_.Quiver

section FiniteDecidability

/-- Every cycle `c : Path v v` on a `Fintype` vertex set has length at most `Fintype.card V`. -/
theorem Path.length_le_card_of_isCycle {V : Type u} [_root_.Quiver.{v} V] [Fintype V] {v : V}
    {c : Path v v} (hc : c.IsCycle) : c.length ≤ Fintype.card V := by
  have hlen : c.vertices.dropLast.length = c.length := by simp [Path.vertices_length]
  exact hlen ▸ hc.2.length_le_card

/-- Cast-free computable multiset of all directed paths of exact length `k` starting at `u` on a
finite quiver (paired with their target vertex). -/
@[expose] def outPathsOfLength {V : Type u} [_root_.Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] (u : V) (n : ℕ) : Multiset (Σ v : V, Path u v) :=
  Nat.rec ({⟨u, Path.nil⟩} : Multiset (Σ v : V, Path u v))
    (fun _ ih ↦ ih.bind fun ⟨w, p⟩ ↦
      (Finset.univ : Finset V).val.bind fun v ↦
        (Finset.univ : Finset (w ⟶ v)).val.map fun e ↦ ⟨v, p.cons e⟩) n

/-- Membership `⟨v, p⟩ ∈ outPathsOfLength u k` is equivalent to `p.length = k`. -/
theorem mem_outPathsOfLength_iff {V : Type u} [_root_.Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {u v : V} (p : Path u v) (k : ℕ) :
    (⟨v, p⟩ : Σ w : V, Path u w) ∈ outPathsOfLength u k ↔ p.length = k := by
  induction k generalizing v with
  | zero =>
    cases p with
    | nil => simp [outPathsOfLength]
    | cons p' e =>
      constructor
      · intro h
        have hlen := congrArg (fun q : Σ w : V, Path u w ↦ q.2.length)
          (Multiset.mem_singleton.mp h)
        simp at hlen
      · simp
  | succ k ih =>
    constructor
    · intro h
      dsimp only [outPathsOfLength] at h
      rw [Multiset.mem_bind] at h
      obtain ⟨⟨w, p'⟩, hp', hw⟩ := h
      rw [Multiset.mem_bind] at hw
      obtain ⟨v', -, hv'⟩ := hw
      rw [Multiset.mem_map] at hv'
      obtain ⟨e, -, heq⟩ := hv'
      have hlen := congrArg (fun q : Σ x : V, Path u x ↦ q.2.length) heq
      dsimp only at hlen
      rw [← hlen, Path.length_cons, (ih p').mp hp']
    · intro hlen
      cases p with
      | nil => simp at hlen
      | cons p' e =>
        rename_i w
        rw [Path.length_cons, Nat.add_right_cancel_iff] at hlen
        dsimp only [outPathsOfLength]
        rw [Multiset.mem_bind]
        refine ⟨⟨w, p'⟩, (ih p').mpr hlen, ?_⟩
        rw [Multiset.mem_bind]
        refine ⟨v, Finset.mem_univ_val v, ?_⟩
        exact Multiset.mem_map.mpr ⟨e, Finset.mem_univ_val e, rfl⟩

/-- Cast-free computable boolean test for `Path.HasExit` on a finite quiver with decidable
equality. -/
@[expose] def Path.hasExitBool {V : Type u} [_root_.Quiver.{v} V] [Fintype V] [DecidableEq V]
    [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)]
    {u v : V} (p : Path u v) : Bool :=
  @Path.rec V _ u (fun _ _ ↦ Bool) false
    (fun {x y} _ e ih ↦
      ih || decide (∃ z : V, z ≠ y ∧ (Finset.univ : Finset (x ⟶ z)).Nonempty)
         || decide (∃ f : x ⟶ y, f ≠ e)) v p

/-- `Path.hasExitBool p = true` if and only if `p.HasExit`. -/
theorem Path.hasExitBool_eq_true_iff {V : Type u} [_root_.Quiver.{v} V] [Fintype V] [DecidableEq V]
    [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)] {u v : V} (p : Path u v) :
    Path.hasExitBool p = true ↔ p.HasExit := by
  induction p with
  | nil => simp [Path.hasExitBool]
  | cons p' e ih =>
    rename_i x y
    have hcons : p'.cons e = p'.comp e.toPath := rfl
    change (Path.hasExitBool p' ||
      decide (∃ z : V, z ≠ y ∧ (Finset.univ : Finset (x ⟶ z)).Nonempty) ||
      decide (∃ f : x ⟶ y, f ≠ e)) = true ↔ _
    rw [Bool.or_assoc, Bool.or_eq_true, ih, Bool.or_eq_true,
      decide_eq_true_eq, decide_eq_true_eq, hcons, Path.hasExit_comp, Path.hasExit_toPath]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro (⟨z, hzy, ⟨f, -⟩⟩ | ⟨f, hfe⟩)
      · exact ⟨z, f, fun heq ↦ hzy (congrArg Sigma.fst heq)⟩
      · exact ⟨y, f, fun heq ↦ hfe (eq_of_heq (Sigma.mk.inj heq).2)⟩
    · rintro ⟨z, f, hne⟩
      by_cases hzy : z = y
      · subst hzy
        exact Or.inr ⟨f, fun hfe ↦ hne (congrArg _ hfe)⟩
      · exact Or.inl ⟨z, hzy, ⟨f, Finset.mem_univ f⟩⟩

/-- On a finite quiver, `EveryCycleHasExit V` holds iff every closed path in `outPathsOfLength u k`
(`q.1 = u`, `1 ≤ k ≤ Fintype.card V`) satisfies `hasExitBool = true`. -/
theorem everyCycleHasExit_iff_outPathsOfLength {V : Type u} [_root_.Quiver.{v} V] [Fintype V]
    [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)] :
    EveryCycleHasExit V ↔
      ∀ u : V, ∀ k ∈ Finset.Icc 1 (Fintype.card V),
        ∀ q ∈ outPathsOfLength u k, q.1 = u → Path.hasExitBool q.2 = true := by
  constructor
  · rintro hL u k hk ⟨v, p⟩ hp hv; dsimp only at hv; subst v
    rw [Path.hasExitBool_eq_true_iff]
    have hlen : p.length = k := (mem_outPathsOfLength_iff p k).mp hp
    have hpos : 0 < p.length := by rw [hlen]; exact (Finset.mem_Icc.mp hk).1
    exact (everyCycleHasExit_iff_forall_closedPath_hasExit.mp hL) u p hpos
  · intro hall u c hc
    rw [← Path.hasExitBool_eq_true_iff]
    exact hall u c.length (Finset.mem_Icc.mpr ⟨hc.length_pos, Path.length_le_card_of_isCycle hc⟩)
      ⟨u, c⟩ ((mem_outPathsOfLength_iff c c.length).mpr rfl) rfl

/-- Computable `Decidable` instance for `EveryCycleHasExit V` on a finite quiver via cast-free
bounded closed-path multiset enumeration (`1 ≤ k ≤ Fintype.card V`). -/
instance decidableEveryCycleHasExit (V : Type u) [_root_.Quiver.{v} V] [Fintype V]
    [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)] :
    Decidable (EveryCycleHasExit V) :=
  decidable_of_iff' _ everyCycleHasExit_iff_outPathsOfLength

/-- Finite-set reformulation of hereditary-saturated triviality on a finite quiver `V`. -/
theorem forall_hereditarySaturated_eq_empty_or_univ_iff_finset {V : Type u} [_root_.Quiver.{v} V]
    [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] :
    (∀ H : Set V, IsHereditarySaturated H → H = ∅ ∨ H = Set.univ) ↔
      ∀ S : Finset V,
        ((∀ u ∈ S, ∀ v : V, (Finset.univ : Finset (u ⟶ v)).Nonempty → v ∈ S) ∧
         (∀ u : V, (∃ v : V, (Finset.univ : Finset (u ⟶ v)).Nonempty) →
           (∀ v : V, (Finset.univ : Finset (u ⟶ v)).Nonempty → v ∈ S) → u ∈ S)) →
        S = ∅ ∨ S = Finset.univ := by
  have hrow : IsRowFinite V := isRowFinite_of_finite
  constructor
  · intro hall S ⟨hher, hsat⟩
    have hH : IsHereditarySaturated (S : Set V) := by
      refine ⟨fun u v hu ⟨e⟩ ↦ hher u hu v ⟨e, Finset.mem_univ e⟩, fun u hu hstar ↦ ?_⟩
      obtain ⟨⟨v₀, e₀⟩⟩ := (isRegularVertex_iff_nonempty_star.mp hu).1
      exact hsat u ⟨v₀, ⟨e₀, Finset.mem_univ e₀⟩⟩ fun v ⟨e, _⟩ ↦ hstar ⟨v, e⟩
    rcases hall (S : Set V) hH with hemp | huniv
    · left; exact Finset.coe_eq_empty.mp hemp
    · right; exact Finset.coe_eq_univ.mp huniv
  · intro hall H ⟨hher, hsat⟩
    classical
    let S : Finset V := Finset.univ.filter (· ∈ H)
    have hmem_S : ∀ u : V, u ∈ S ↔ u ∈ H := fun u ↦ by simp [S]
    have hher' : ∀ u ∈ S, ∀ v : V, (Finset.univ : Finset (u ⟶ v)).Nonempty → v ∈ S :=
      fun u hu v ⟨e, _⟩ ↦ (hmem_S v).mpr (hher ((hmem_S u).mp hu) ⟨e⟩)
    have hsat' : ∀ u : V, (∃ v : V, (Finset.univ : Finset (u ⟶ v)).Nonempty) →
        (∀ v : V, (Finset.univ : Finset (u ⟶ v)).Nonempty → v ∈ S) → u ∈ S := by
      intro u ⟨v₀, ⟨e₀, _⟩⟩ hstar
      have hreg : IsRegularVertex u := isRegularVertex_iff_nonempty_star.mpr ⟨⟨⟨v₀, e₀⟩⟩, hrow u⟩
      exact (hmem_S u).mpr (hsat hreg fun ⟨v, e⟩ ↦ (hmem_S v).mp (hstar v ⟨e, Finset.mem_univ e⟩))
    rcases hall S ⟨hher', hsat'⟩ with hemp | huniv
    · left; ext u; rw [← hmem_S, hemp]; simp
    · right; ext u; rw [← hmem_S, huniv]; simp

/-- Computable `Decidable` instance for hereditary-saturated triviality on a finite quiver via
`Finset V` enumeration. -/
instance decidableForallHereditarySaturatedTrivial (V : Type u) [_root_.Quiver.{v} V]
    [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)] :
    Decidable (∀ H : Set V, IsHereditarySaturated H → H = ∅ ∨ H = Set.univ) :=
  decidable_of_iff' _ forall_hereditarySaturated_eq_empty_or_univ_iff_finset

/-- Unconditional finite-quiver simplicity characterization incorporating
`(Finset.univ : Finset V).Nonempty` for computable decision procedures. -/
theorem LeavittPathAlgebra.isSimpleRing_iff_finset_nonempty (K : Type w) [Field K]
    (V : Type u) [_root_.Quiver.{v} V] [Fintype V] [∀ a b : V, Finite (a ⟶ b)] :
    IsSimpleRing (_root_.Quiver.LeavittPathAlgebra K V) ↔
      (Finset.univ : Finset V).Nonempty ∧
        (∀ H : Set V, IsHereditarySaturated H → H = ∅ ∨ H = Set.univ) ∧
        EveryCycleHasExit V := by
  by_cases hne : (Finset.univ : Finset V).Nonempty
  · have _ : Nonempty V := hne.to_type
    rw [LeavittPathAlgebra.isSimpleRing_iff K isRowFinite_of_finite]
    exact ⟨fun h ↦ ⟨hne, h⟩, fun h ↦ h.2⟩
  · refine ⟨fun hS ↦ False.elim ?_, fun h ↦ False.elim (hne h.1)⟩
    have hemp : (Finset.univ : Finset V) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have _ : IsEmpty V := Finset.univ_eq_empty_iff.mp hemp
    have _ : Subsingleton (_root_.Quiver.LeavittPathAlgebra K V) :=
      (NonUnitalLeavittPathAlgebra.algEquivLeavittPathAlgebra K V).symm.injective.subsingleton
    have _ : Nontrivial (_root_.Quiver.LeavittPathAlgebra K V) :=
      @IsSimpleRing.instNontrivial _ _ hS
    exact false_of_nontrivial_of_subsingleton (_root_.Quiver.LeavittPathAlgebra K V)

/-- **Computable Decidability of Simplicity on Finite Quivers**: for any field `K` and any finite
quiver `V` with decidable equality and `Fintype`/decidable arrow types,
`IsSimpleRing (Quiver.LeavittPathAlgebra K V)` admits a computable `Decidable` instance via finite
hereditary-saturated and bounded-cycle checks. -/
instance LeavittPathAlgebra.decidableIsSimpleRing (K : Type w) [Field K]
    (V : Type u) [_root_.Quiver.{v} V] [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)]
    [∀ a b : V, DecidableEq (a ⟶ b)] :
    Decidable (IsSimpleRing (_root_.Quiver.LeavittPathAlgebra K V)) :=
  decidable_of_iff' _ (LeavittPathAlgebra.isSimpleRing_iff_finset_nonempty K V)

end FiniteDecidability

/-! ### 5. Infinite-vertex non-unital simple Leavitt path algebra model -/

/-- The doubly infinite bidirectional integer line quiver: vertices indexed by `ℤ` with outgoing
unit-step arrows `n ⟶ n + 1` and `n ⟶ n - 1` at every vertex. -/
structure BidirectionalIntQuiver : Type where
  /-- Underlying integer coordinate of a vertex. -/
  val : ℤ
  deriving DecidableEq

namespace BidirectionalIntQuiver

/-- `BidirectionalIntQuiver` is nonempty (inhabited by vertex `⟨0⟩`). -/
instance instNonempty : Nonempty BidirectionalIntQuiver := ⟨⟨0⟩⟩

/-- `BidirectionalIntQuiver` has infinitely many vertices via `ℤ ↪ BidirectionalIntQuiver`. -/
instance instInfinite : Infinite BidirectionalIntQuiver :=
  Infinite.of_injective (fun z : ℤ ↦ (⟨z⟩ : BidirectionalIntQuiver)) fun _ _ h ↦
    congrArg BidirectionalIntQuiver.val h

/-- Arrow type of `BidirectionalIntQuiver`: unit increment `stepUp` (`v.val = u.val + 1`) and unit
decrement `stepDown` (`v.val = u.val - 1`). -/
inductive Hom (u v : BidirectionalIntQuiver) : Type
  /-- Forward unit-step arrow from `u` to `u + 1`. -/
  | stepUp (h : v.val = u.val + 1) : Hom u v
  /-- Backward unit-step arrow from `u` to `u - 1`. -/
  | stepDown (h : v.val = u.val - 1) : Hom u v
  deriving DecidableEq

/-- `Quiver` structure on `BidirectionalIntQuiver`. -/
instance instQuiver : _root_.Quiver BidirectionalIntQuiver := ⟨Hom⟩

/-- Every vertex `u` of `BidirectionalIntQuiver` has outgoing star of cardinality `2` and is
therefore row-finite. -/
theorem isRowFinite : IsRowFinite BidirectionalIntQuiver := by
  rintro ⟨n⟩
  refine Finite.of_surjective (α := Bool)
    (fun b ↦ if b then ⟨⟨n + 1⟩, Hom.stepUp rfl⟩ else ⟨⟨n - 1⟩, Hom.stepDown rfl⟩) ?_
  rintro ⟨⟨m⟩, e⟩
  cases e with
  | stepUp h => dsimp only at h; subst h; exact ⟨true, rfl⟩
  | stepDown h => dsimp only at h; subst h; exact ⟨false, rfl⟩

/-- Every hereditary subset of `BidirectionalIntQuiver` is `∅` or `Set.univ`. -/
theorem eq_empty_or_univ_of_isHereditarySet {H : Set BidirectionalIntQuiver}
    (hH : IsHereditarySet H) : H = ∅ ∨ H = Set.univ := by
  by_cases hemp : H = ∅
  · exact Or.inl hemp
  · right
    obtain ⟨⟨z₀⟩, hz₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    have hup : ∀ k : ℕ, (⟨z₀ + k⟩ : BidirectionalIntQuiver) ∈ H := by
      intro k
      induction k with
      | zero => simpa using hz₀
      | succ k ih =>
        exact hH ih ⟨Hom.stepUp (by dsimp only; push_cast; ring)⟩
    have hdown : ∀ k : ℕ, (⟨z₀ - k⟩ : BidirectionalIntQuiver) ∈ H := by
      intro k
      induction k with
      | zero => simpa using hz₀
      | succ k ih =>
        exact hH ih ⟨Hom.stepDown (by dsimp only; push_cast; ring)⟩
    ext ⟨z⟩
    simp only [Set.mem_univ, iff_true]
    by_cases hle : z₀ ≤ z
    · have hk : z = z₀ + ((z - z₀).toNat : ℤ) := by omega
      rw [hk]; exact hup (z - z₀).toNat
    · have hk : z = z₀ - ((z₀ - z).toNat : ℤ) := by omega
      rw [hk]; exact hdown (z₀ - z).toNat

/-- Every cycle in `BidirectionalIntQuiver` has an exit, since every vertex emits two arrows to
distinct targets `n + 1 ≠ n - 1`. -/
theorem everyCycleHasExit : EveryCycleHasExit BidirectionalIntQuiver := by
  intro v c hc
  cases c with
  | nil => exact False.elim (Nat.lt_irrefl 0 hc.length_pos)
  | cons p' e =>
    rename_i w
    have hcons : p'.cons e = p'.comp e.toPath := rfl
    rw [hcons, Path.hasExit_comp]
    right
    rw [Path.hasExit_toPath]
    cases e with
    | stepUp h =>
      refine ⟨⟨w.val - 1⟩, Hom.stepDown rfl, fun heq ↦ ?_⟩
      have hval := congrArg (fun s : Star w ↦ s.1.val) heq
      dsimp only at hval; omega
    | stepDown h =>
      refine ⟨⟨w.val + 1⟩, Hom.stepUp rfl, fun heq ↦ ?_⟩
      have hval := congrArg (fun s : Star w ↦ s.1.val) heq
      dsimp only at hval; omega

/-- Over any field `K`, `NonUnitalLeavittPathAlgebra K BidirectionalIntQuiver` is a simple ring. -/
theorem isSimpleRing (K : Type w) [Field K] :
    IsSimpleRing (NonUnitalLeavittPathAlgebra K BidirectionalIntQuiver) :=
  (NonUnitalLeavittPathAlgebra.isSimpleRing_iff K isRowFinite).mpr
    ⟨fun _ hH ↦ eq_empty_or_univ_of_isHereditarySet hH.1, everyCycleHasExit⟩

/-- Over any nontrivial commutative ring `k`, `NonUnitalLeavittPathAlgebra k BidirectionalIntQuiver`
has **no** two-sided multiplicative identity. -/
theorem not_exists_two_sided_one (k : Type w) [CommRing k] [Nontrivial k] :
    ¬ ∃ e : NonUnitalLeavittPathAlgebra k BidirectionalIntQuiver, ∀ x, e * x = x ∧ x * e = x :=
  NonUnitalLeavittPathAlgebra.not_exists_two_sided_one_of_infinite (V := BidirectionalIntQuiver) k

end BidirectionalIntQuiver

end PaperLib.Quiver
