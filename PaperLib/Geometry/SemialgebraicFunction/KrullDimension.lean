module

public import PaperLib.Geometry.RealAlgebraic.Dimension
public import PaperLib.Geometry.SemialgebraicFunction.MaximalSpectrum
public import PaperLib.Geometry.SemialgebraicFunction.TietzeExtension
public import PaperLib.Geometry.SemialgebraicFunction.TranscendenceDegree
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.AlgebraicDependence

import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Krull Dimension of Bounded Semialgebraic Functions

This module establishes the Krull dimension equality $\dim_{\mathrm{Krull}}(\mathcal{S}^*(X)) =
\dim(X)$ for the $\mathbb{R}$-algebra $\mathcal{S}^*(X)$ of bounded continuous semialgebraic
functions on a semialgebraic subset $X \subseteq \mathbb{R}^n$ (`Fernando--Gamboa 2015`, Rev. Mat.
Iberoam., Thms. 1.1–1.2; `Bochnak--Coste--Roy 1998`, Prop. 2.8.12), building on the upper bounds
in `PaperLib.Geometry.SemialgebraicFunction.TranscendenceDegree`:

1. **Iterated orthant-germ prime chains on Euclidean closed balls** (`Fernando--Gamboa 2015`,
   Thm. 1.2): for any Euclidean closed ball $B = \overline{B}_2(y_0, r) \subseteq \mathbb{R}^d$
   with $r > 0$, iterated one-sided coordinate limits along the flag $\{y_0\} \subset \dots \subset
   B$ produce a strictly increasing chain of $d + 1$ prime ideals
   $\mathfrak{p}_0 \subsetneq \mathfrak{p}_1 \subsetneq \dots \subsetneq \mathfrak{p}_d =
   \mathfrak{m}_{y_0}$ in $\mathcal{S}^*(B)$ terminating at the fixed maximal ideal of $y_0$.
2. **Cylindrical algebraic cell pullback and Krull dimension equality** (`Bochnak--Coste--Roy 1998`,
   Prop. 2.8.12; `Fernando--Gamboa 2015`, Thms. 1.1 & 1.2): every nonempty semialgebraic set
   $X \subseteq \mathbb{R}^n$ of dimension $d$ contains a locally closed cylindrical algebraic
   decomposition cell $E$ mapped homeomorphically onto an open subset of $\mathbb{R}^d$ by a
   coordinate projection. Pulling back a closed-ball prime chain along the surjective
   Delfs--Knebusch restriction homomorphism $\mathcal{S}^*(X) \twoheadrightarrow \mathcal{S}^*(K)$
   yields a strictly increasing prime chain of length $d$ in $\mathcal{S}^*(X)$ terminating at a
   fixed maximal ideal, proving $\dim_{\mathrm{Krull}}(\mathcal{S}^*(X)) = \dim(X)$.
3. **Domain-authentic witnesses**: evaluation on the real line
   $\dim_{\mathrm{Krull}}(\mathcal{S}^*(\mathbb{R}^1)) = 1$ and on a singleton
   $\dim_{\mathrm{Krull}}(\mathcal{S}^*(\{0\})) = 0$.

## Main declarations

- `Semialgebraic.exists_strictMono_prime_chain_closedBall`
- `Semialgebraic.exists_strictMono_prime_chain_boundedSemialgebraicSubalgebra`
- `Semialgebraic.ringKrullDim_boundedSemialgebraicSubalgebra_eq`
- `Semialgebraic.ringKrullDim_boundedSemialgebraicSubalgebra_univ`
- `Semialgebraic.ringKrullDim_boundedSemialgebraicSubalgebra_univ_finOne`
- `Semialgebraic.ringKrullDim_boundedSemialgebraicSubalgebra_singleton`
-/

public section

open Filter MvPolynomial Set TauCeti Topology

namespace Semialgebraic

/-! ### 1. Iterated orthant-germ prime chains on Euclidean closed balls -/

section ClosedBallPrimeChain

private def OrthantGermZero {δ₀ : ℝ} : ∀ {m : ℕ}, ((Fin m → ℝ) → ℝ) → Prop
  | 0, F => F 0 = 0
  | m + 1, F =>
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧
      ∀ t : ℝ, 0 < t → t < δ →
        OrthantGermZero (δ₀ := δ₀) fun u : Fin m → ℝ ↦ F (Fin.cons t u)

private lemma orthantGermZero_zero : ∀ {m : ℕ} {δ₀ : ℝ}, 0 < δ₀ →
    OrthantGermZero (m := m) (δ₀ := δ₀) 0
  | 0, _, _ => rfl
  | _ + 1, δ₀, hδ₀ => ⟨δ₀, hδ₀, le_rfl, fun _ _ _ ↦ orthantGermZero_zero hδ₀⟩

private lemma orthantGermZero_add : ∀ {m : ℕ} {δ₀ : ℝ} {F G : (Fin m → ℝ) → ℝ},
    OrthantGermZero (δ₀ := δ₀) F → OrthantGermZero (δ₀ := δ₀) G →
      OrthantGermZero (δ₀ := δ₀) (F + G)
  | 0, _, F, G, hF, hG => by
    change (F + G) 0 = 0
    simp only [Pi.add_apply]
    rw [show F 0 = 0 from hF, show G 0 = 0 from hG, add_zero]
  | _ + 1, δ₀, _, _, ⟨δ₁, hδ₁, hδ₁_le, hF⟩, ⟨δ₂, hδ₂, hδ₂_le, hG⟩ =>
    ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (min_le_left _ _).trans hδ₁_le, fun t ht0 ht ↦
      orthantGermZero_add (hF t ht0 (ht.trans_le (min_le_left _ _)))
        (hG t ht0 (ht.trans_le (min_le_right _ _)))⟩

private lemma orthantGermZero_smul : ∀ {m : ℕ} {δ₀ : ℝ} (c : ℝ) {F : (Fin m → ℝ) → ℝ},
    OrthantGermZero (δ₀ := δ₀) F → OrthantGermZero (δ₀ := δ₀) (fun u ↦ c * F u)
  | 0, _, c, F, hF => by
    change c * F 0 = 0
    rw [show F 0 = 0 from hF, mul_zero]
  | _ + 1, δ₀, c, _, ⟨δ, hδ, hδ_le, hF⟩ =>
    ⟨δ, hδ, hδ_le, fun t ht0 ht ↦ orthantGermZero_smul c (hF t ht0 ht)⟩

private lemma orthantGermZero_ne_one : ∀ {m : ℕ} {δ₀ : ℝ}, 0 < δ₀ →
    ¬ OrthantGermZero (m := m) (δ₀ := δ₀) 1
  | 0, _, _ => one_ne_zero
  | _ + 1, _, hδ₀ => fun ⟨δ, hδ, _, h1⟩ ↦
    orthantGermZero_ne_one hδ₀ (h1 (δ / 2) (half_pos hδ) (half_lt_self hδ))

private lemma orthantGermZero_congr :
    ∀ {m : ℕ} {δ₀ : ℝ} {F G : (Fin m → ℝ) → ℝ},
      (∀ u : Fin m → ℝ, (∀ i : Fin m, 0 ≤ u i ∧ u i ≤ δ₀) → F u = G u) →
      OrthantGermZero (δ₀ := δ₀) F → OrthantGermZero (δ₀ := δ₀) G
  | 0, _, _, _, hfg, hF => by
    simp only [OrthantGermZero] at hF ⊢
    rw [← hfg 0 (fun i ↦ Fin.elim0 i), hF]
  | _ + 1, δ₀, _, _, hfg, ⟨δ, hδ, hδ_le, hF⟩ =>
    ⟨δ, hδ, hδ_le, fun t ht0 ht ↦
      orthantGermZero_congr
        (fun u hu ↦ hfg (Fin.cons t u)
          (Fin.cases ⟨ht0.le, ht.le.trans hδ_le⟩ hu))
        (hF t ht0 ht)⟩

private lemma isSemialgebraic_setOf_orthantGermZero_zero {α : Type} [Finite α]
    {δ₀ : ℝ} {G : (α ⊕ Fin 0 → ℝ) → ℝ}
    (hG : IsSemialgebraicOn (fun w (_ : Unit) ↦ G w)
      {w : α ⊕ Fin 0 → ℝ | ∀ i : Fin 0, 0 ≤ w (.inr i) ∧ w (.inr i) ≤ δ₀}) :
    IsSemialgebraic
      {a : α → ℝ | OrthantGermZero (δ₀ := δ₀) fun u : Fin 0 → ℝ ↦ G (Sum.elim a u)} := by
  have hdom : {w : α ⊕ Fin 0 → ℝ | ∀ i : Fin 0, 0 ≤ w (.inr i) ∧ w (.inr i) ≤ δ₀} = Set.univ := by
    ext w; simp
  rw [hdom] at hG
  let φ : (α → ℝ) → α ⊕ Fin 0 → ℝ := fun a ↦ Sum.elim a 0
  have hφ : IsSemialgebraicOn φ Set.univ := by
    refine IsSemialgebraicOn.pi isSemialgebraic_univ fun j ↦ ?_
    cases j with
    | inl i =>
      convert isSemialgebraicOn_eval (fun _ : Unit ↦ (X i : MvPolynomial α ℝ)) isSemialgebraic_univ
        using 1
      funext a _; simp [φ]
    | inr i => exact Fin.elim0 i
  have hcomp : IsSemialgebraicOn (fun a (_ : Unit) ↦ G (Sum.elim a 0)) Set.univ :=
    hG.comp hφ fun _ _ ↦ trivial
  convert hcomp.isSemialgebraic_inter_preimage
    (by simpa using isSemialgebraic_eval_eq_zero (X () : MvPolynomial Unit ℝ)) using 1
  ext a; simp [OrthantGermZero]

private lemma isSemialgebraic_orthantGermZero_body {α : Type}
    {δ₀ : ℝ} {E' : Set (α ⊕ Unit → ℝ)} (hE' : IsSemialgebraic E') :
    IsSemialgebraic
      {a : α → ℝ | ∃ d : ℝ, 0 < d ∧ d ≤ δ₀ ∧ ∀ t : ℝ, 0 < t → t < d →
        Sum.elim a (fun _ : Unit ↦ t) ∈ E'} := by
  classical
  let p₂ : α ⊕ Unit → MvPolynomial ((α ⊕ Unit) ⊕ Unit) ℝ :=
    Sum.elim (fun i ↦ X (.inl (.inl i))) (fun _ ↦ X (.inr ()))
  have h := ((isSemialgebraic_eval_pos (X (.inr ()) : MvPolynomial (α ⊕ Unit) ℝ)).inter
    ((isSemialgebraic_eval_le (X (.inr ())) (MvPolynomial.C δ₀)).inter
      (((isSemialgebraic_eval_nonpos (X (.inr ()) : MvPolynomial ((α ⊕ Unit) ⊕ Unit) ℝ)).union
        ((isSemialgebraic_eval_le (X (.inl (.inr ()))) (X (.inr ()))).union
          (hE'.preimage_eval p₂))).setOf_forall_sumElim))).setOf_exists_sumElim
  have hp₂_eq : ∀ (w : α ⊕ Unit → ℝ) (y : Unit → ℝ),
      (fun j ↦ eval (Sum.elim w y) (p₂ j)) =
        Sum.elim (w ∘ Sum.inl) (fun _ : Unit ↦ y ()) := fun w y ↦ by
    ext (i | _) <;> simp [p₂]
  convert h using 1
  ext a
  simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff, mem_union, eval_X,
    eval_C, hp₂_eq, Sum.elim_comp_inl]
  constructor
  · rintro ⟨δ, hδ0', hδ_le, hall⟩
    refine ⟨fun _ ↦ δ, hδ0', hδ_le, fun y ↦ ?_⟩
    rcases lt_trichotomy (y ()) 0 with hlt0 | heq0 | hgt0
    · exact Or.inl hlt0.le
    · exact Or.inl heq0.le
    · rcases lt_or_ge (y ()) δ with hlt | hle
      · exact Or.inr (Or.inr (hall (y ()) hgt0 hlt))
      · exact Or.inr (Or.inl hle)
  · rintro ⟨e, he0, he_le, hall⟩
    refine ⟨e (), he0, he_le, fun t ht0 ht ↦ ?_⟩
    rcases hall (fun _ ↦ t) with hle0 | (hle | hmem)
    · simp only [Sum.elim_inr] at hle0; linarith
    · simp only [Sum.elim_inl, Sum.elim_inr] at hle; linarith
    · exact hmem

private lemma isSemialgebraic_setOf_orthantGermZero_succ {m : ℕ} {α : Type} [Finite α]
    {δ₀ : ℝ} (_hδ₀ : 0 < δ₀)
    (ih : ∀ {β : Type} [Finite β] {H : (β ⊕ Fin m → ℝ) → ℝ},
      IsSemialgebraicOn (fun w (_ : Unit) ↦ H w)
        {w : β ⊕ Fin m → ℝ | ∀ i : Fin m, 0 ≤ w (.inr i) ∧ w (.inr i) ≤ δ₀} →
      IsSemialgebraic
        {b : β → ℝ | OrthantGermZero (δ₀ := δ₀) fun u : Fin m → ℝ ↦ H (Sum.elim b u)})
    {G : (α ⊕ Fin (m + 1) → ℝ) → ℝ}
    (hG : IsSemialgebraicOn (fun w (_ : Unit) ↦ G w)
      {w : α ⊕ Fin (m + 1) → ℝ | ∀ i : Fin (m + 1), 0 ≤ w (.inr i) ∧ w (.inr i) ≤ δ₀}) :
    IsSemialgebraic
      {a : α → ℝ | OrthantGermZero (δ₀ := δ₀) fun u : Fin (m + 1) → ℝ ↦ G (Sum.elim a u)} := by
  classical
  let ψ : ((α ⊕ Unit) ⊕ Fin m → ℝ) → α ⊕ Fin (m + 1) → ℝ := fun w ↦
    Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (Fin.cons (w (.inl (.inr ()))) (w ∘ Sum.inr))
  let G'' : ((α ⊕ Unit) ⊕ Fin m → ℝ) → ℝ := fun w ↦
    if 0 ≤ w (.inl (.inr ())) ∧ w (.inl (.inr ())) ≤ δ₀ then G (ψ w) else 0
  let D' : Set ((α ⊕ Unit) ⊕ Fin m → ℝ) :=
    {w | ∀ i : Fin m, 0 ≤ w (.inr i) ∧ w (.inr i) ≤ δ₀}
  let T₀ : Set ((α ⊕ Unit) ⊕ Fin m → ℝ) :=
    {w | 0 ≤ w (.inl (.inr ())) ∧ w (.inl (.inr ())) ≤ δ₀}
  let D₀ : Set ((α ⊕ Unit) ⊕ Fin m → ℝ) := D' ∩ T₀
  have hD' : IsSemialgebraic D' := by
    convert IsSemialgebraic.iInter fun i : Fin m ↦
      (isSemialgebraic_eval_nonneg (X (.inr i) : MvPolynomial ((α ⊕ Unit) ⊕ Fin m) ℝ)).inter
        (isSemialgebraic_eval_le (X (.inr i)) (MvPolynomial.C δ₀)) using 1
    ext w; simp [D']
  have hT₀ : IsSemialgebraic T₀ := by
    convert (isSemialgebraic_eval_nonneg (X (.inl (.inr ())) :
        MvPolynomial ((α ⊕ Unit) ⊕ Fin m) ℝ)).inter
      (isSemialgebraic_eval_le (X (.inl (.inr ()))) (MvPolynomial.C δ₀)) using 1
    ext w; simp [T₀]
  have hD₀ : IsSemialgebraic D₀ := hD'.inter hT₀
  have hψ_on : IsSemialgebraicOn ψ D₀ := by
    refine IsSemialgebraicOn.pi hD₀ fun j ↦ ?_
    cases j with
    | inl i =>
      convert isSemialgebraicOn_eval
        (fun _ : Unit ↦ (X (.inl (.inl i)) : MvPolynomial ((α ⊕ Unit) ⊕ Fin m) ℝ)) hD₀ using 1
      funext w _; simp [ψ]
    | inr k =>
      refine Fin.cases ?_ (fun i ↦ ?_) k
      · convert isSemialgebraicOn_eval
          (fun _ : Unit ↦ (X (.inl (.inr ())) : MvPolynomial ((α ⊕ Unit) ⊕ Fin m) ℝ)) hD₀ using 1
        funext w _; simp [ψ]
      · convert isSemialgebraicOn_eval
          (fun _ : Unit ↦ (X (.inr i) : MvPolynomial ((α ⊕ Unit) ⊕ Fin m) ℝ)) hD₀ using 1
        funext w _; simp [ψ]
  have hG''_D₀ : IsSemialgebraicOn (fun w (_ : Unit) ↦ G'' w) (D' ∩ T₀) := by
    refine (hG.comp hψ_on fun w hw k ↦ ?_).congr fun w hw ↦ funext fun _ ↦ by
      have hwT : w ∈ T₀ := hw.2
      dsimp only [G'']
      exact (ite_eq_left_iff.mpr fun hnot ↦ absurd hwT hnot).symm
    have hw' : w ∈ D' ∧ w ∈ T₀ := hw
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simpa [ψ, T₀] using hw'.2
    · simpa [ψ] using hw'.1 i
  have hG''_D' : IsSemialgebraicOn (fun w (_ : Unit) ↦ G'' w) D' :=
    hG''_D₀.glue
      (isSemialgebraicOn_const (fun _ ↦ (0 : ℝ)) (hD'.sdiff hT₀))
      (fun _ _ ↦ funext fun _ ↦ rfl)
      (fun w hw ↦ funext fun _ ↦ by
        dsimp only [G'']
        exact ite_eq_right_iff.mpr fun h ↦ absurd (show w ∈ T₀ from h) hw.2)
  have hbody := isSemialgebraic_orthantGermZero_body (δ₀ := δ₀) (ih hG''_D')
  convert hbody using 1
  ext a
  simp only [mem_ofPred_eq, OrthantGermZero]
  refine ⟨fun ⟨δ, hδ0', hδ_le, hall⟩ ↦ ⟨δ, hδ0', hδ_le, fun t ht0 ht ↦ ?_⟩,
    fun ⟨δ, hδ0', hδ_le, hall⟩ ↦ ⟨δ, hδ0', hδ_le, fun t ht0 ht ↦ ?_⟩⟩
  · have ht_box : 0 ≤ t ∧ t ≤ δ₀ := ⟨ht0.le, ht.le.trans hδ_le⟩
    refine orthantGermZero_congr (fun u _ ↦ ?_) (hall t ht0 ht)
    simp [G'', ψ, ht_box, Function.comp_def]
  · have ht_box : 0 ≤ t ∧ t ≤ δ₀ := ⟨ht0.le, ht.le.trans hδ_le⟩
    refine orthantGermZero_congr (fun u _ ↦ ?_) (hall t ht0 ht)
    simp [G'', ψ, ht_box, Function.comp_def]

private lemma isSemialgebraic_setOf_orthantGermZero :
    ∀ {m : ℕ} {α : Type} [Finite α] {δ₀ : ℝ} (_hδ₀ : 0 < δ₀)
      {G : (α ⊕ Fin m → ℝ) → ℝ},
      IsSemialgebraicOn (fun w (_ : Unit) ↦ G w)
        {w : α ⊕ Fin m → ℝ | ∀ i : Fin m, 0 ≤ w (.inr i) ∧ w (.inr i) ≤ δ₀} →
      IsSemialgebraic
        {a : α → ℝ | OrthantGermZero (δ₀ := δ₀) fun u : Fin m → ℝ ↦ G (Sum.elim a u)}
  | 0, _, _, _, _, _, hG => isSemialgebraic_setOf_orthantGermZero_zero hG
  | _ + 1, _, _, _, hδ₀, _, hG =>
    isSemialgebraic_setOf_orthantGermZero_succ hδ₀
      (fun hH ↦ isSemialgebraic_setOf_orthantGermZero hδ₀ hH) hG

private lemma orthantGermZero_mul_or :
    ∀ {m : ℕ} {δ₀ : ℝ} (_hδ₀ : 0 < δ₀) {F G : (Fin m → ℝ) → ℝ},
      IsSemialgebraicOn (fun u (_ : Unit) ↦ F u)
        {u : Fin m → ℝ | ∀ i : Fin m, 0 ≤ u i ∧ u i ≤ δ₀} →
      OrthantGermZero (δ₀ := δ₀) (F * G) →
        OrthantGermZero (δ₀ := δ₀) F ∨ OrthantGermZero (δ₀ := δ₀) G
  | 0, _, _, _, _, _, hFG => mul_eq_zero.mp hFG
  | m + 1, δ₀, hδ₀, F, G, hF_on, ⟨δ, hδ, hδ_le, hFG⟩ => by
    let F₂ : (Fin 1 ⊕ Fin m → ℝ) → ℝ := fun w ↦ F (Fin.cons (w (.inl 0)) (w ∘ Sum.inr))
    let ψ : (Fin 1 ⊕ Fin m → ℝ) → Fin (m + 1) → ℝ := fun w ↦
      Fin.cons (w (.inl 0)) (w ∘ Sum.inr)
    let D₂ : Set (Fin 1 ⊕ Fin m → ℝ) :=
      {w | ∀ i : Fin m, 0 ≤ w (.inr i) ∧ w (.inr i) ≤ δ₀}
    let T₂₀ : Set (Fin 1 ⊕ Fin m → ℝ) :=
      {w | 0 ≤ w (.inl 0) ∧ w (.inl 0) ≤ δ₀}
    let D₂₀ : Set (Fin 1 ⊕ Fin m → ℝ) := D₂ ∩ T₂₀
    have hD₂ : IsSemialgebraic D₂ := by
      convert IsSemialgebraic.iInter fun i : Fin m ↦
        (isSemialgebraic_eval_nonneg (X (.inr i) : MvPolynomial (Fin 1 ⊕ Fin m) ℝ)).inter
          (isSemialgebraic_eval_le (X (.inr i)) (MvPolynomial.C δ₀)) using 1
      ext w; simp [D₂]
    have hT₂₀ : IsSemialgebraic T₂₀ := by
      convert (isSemialgebraic_eval_nonneg (X (.inl 0) : MvPolynomial (Fin 1 ⊕ Fin m) ℝ)).inter
        (isSemialgebraic_eval_le (X (.inl 0)) (MvPolynomial.C δ₀)) using 1
      ext w; simp [T₂₀]
    have hD₂₀ : IsSemialgebraic D₂₀ := hD₂.inter hT₂₀
    have hψ_on : IsSemialgebraicOn ψ D₂₀ := by
      refine IsSemialgebraicOn.pi hD₂₀ fun k ↦ ?_
      refine Fin.cases ?_ (fun i ↦ ?_) k
      · convert isSemialgebraicOn_eval
          (fun _ : Unit ↦ (X (.inl 0) : MvPolynomial (Fin 1 ⊕ Fin m) ℝ)) hD₂₀ using 1
        funext w _; simp [ψ]
      · convert isSemialgebraicOn_eval
          (fun _ : Unit ↦ (X (.inr i) : MvPolynomial (Fin 1 ⊕ Fin m) ℝ)) hD₂₀ using 1
        funext w _; simp [ψ]
    have hF₂_D₂₀ : IsSemialgebraicOn (fun w (_ : Unit) ↦ F₂ w) (D₂ ∩ T₂₀) := by
      refine (hF_on.comp hψ_on fun w hw k ↦ ?_).congr fun _ _ ↦ rfl
      have hw' : w ∈ D₂ ∧ w ∈ T₂₀ := hw
      refine Fin.cases ?_ (fun i ↦ ?_) k
      · simpa [ψ, T₂₀] using hw'.2
      · simpa [ψ] using hw'.1 i
    let F₂' : (Fin 1 ⊕ Fin m → ℝ) → ℝ := fun w ↦
      if 0 ≤ w (.inl 0) ∧ w (.inl 0) ≤ δ₀ then F₂ w else 0
    have hF₂'_D₂ : IsSemialgebraicOn (fun w (_ : Unit) ↦ F₂' w) D₂ :=
      hF₂_D₂₀.glue
        (isSemialgebraicOn_const (fun _ ↦ (0 : ℝ)) (hD₂.sdiff hT₂₀))
        (fun w hw ↦ funext fun _ ↦ by
          dsimp only [F₂']
          exact ite_eq_left_iff.mpr fun hnot ↦ absurd hw.2 hnot)
        (fun w hw ↦ funext fun _ ↦ by
          dsimp only [F₂']
          exact ite_eq_right_iff.mpr fun h ↦ absurd (show w ∈ T₂₀ from h) hw.2)
    let EF_raw : Set (Fin 1 → ℝ) :=
      {s | OrthantGermZero (δ₀ := δ₀) fun u : Fin m → ℝ ↦ F₂' (Sum.elim s u)}
    have hEF_raw : IsSemialgebraic EF_raw := isSemialgebraic_setOf_orthantGermZero hδ₀ hF₂'_D₂
    let EF : Set (Fin 1 → ℝ) :=
      {s : Fin 1 → ℝ | 0 < s 0 ∧ s 0 < δ} ∩ EF_raw
    have hEF : IsSemialgebraic EF := by
      convert ((isSemialgebraic_eval_pos (X 0 : MvPolynomial (Fin 1) ℝ)).inter
        (isSemialgebraic_eval_lt (X 0) (MvPolynomial.C δ))).inter hEF_raw using 1
      ext s; simp [EF]
    by_cases h0_cl : (0 : Fin 1 → ℝ) ∈ _root_.closure EF
    · have h0_not : (0 : Fin 1 → ℝ) ∉ EF := by simp [EF]
      obtain ⟨ε, hε, hdir⟩ := hEF.exists_open_interval_subset_of_mem_closure_sdiff ⟨h0_cl, h0_not⟩
      have hright : {x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 < ε} ⊆ EF := by
        have hdir' : {x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 < ε} ⊆ EF ∨
            {x : Fin 1 → ℝ | -ε < x 0 ∧ x 0 < 0} ⊆ EF := by
          convert hdir using 2
          · ext x; simp
          · ext x; simp
        refine hdir'.resolve_right fun hleft ↦ ?_
        have hmem : (fun _ : Fin 1 ↦ -(ε / 2)) ∈ EF :=
          hleft (show (fun _ : Fin 1 ↦ -(ε / 2)) ∈ {x : Fin 1 → ℝ | -ε < x 0 ∧ x 0 < 0} from
            ⟨by linarith, by linarith⟩)
        have hpos : 0 < -(ε / 2) := hmem.1.1
        linarith
      refine Or.inl ⟨min δ ε, lt_min hδ hε, (min_le_left _ _).trans hδ_le, fun t ht0 ht ↦ ?_⟩
      have hmem : (fun _ : Fin 1 ↦ t) ∈ EF :=
        hright (show (fun _ : Fin 1 ↦ t) ∈ {x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 < ε} from
          ⟨ht0, ht.trans_le (min_le_right _ _)⟩)
      have ht_box : 0 ≤ t ∧ t ≤ δ₀ := ⟨ht0.le, (ht.trans_le (min_le_left _ _)).le.trans hδ_le⟩
      refine orthantGermZero_congr (fun u _ ↦ ?_) hmem.2
      simp [F₂', F₂, ht_box, Function.comp_def]
    · rw [Metric.mem_closure_iff] at h0_cl
      push Not at h0_cl
      obtain ⟨ε, hε, hball⟩ := h0_cl
      refine Or.inr ⟨min δ ε, lt_min hδ hε, (min_le_left _ _).trans hδ_le, fun t ht0 ht ↦ ?_⟩
      have ht_box : 0 ≤ t ∧ t ≤ δ₀ := ⟨ht0.le, (ht.trans_le (min_le_left _ _)).le.trans hδ_le⟩
      have hbox_m : IsSemialgebraic {u : Fin m → ℝ | ∀ i : Fin m, 0 ≤ u i ∧ u i ≤ δ₀} := by
        convert IsSemialgebraic.iInter fun i : Fin m ↦
          (isSemialgebraic_eval_nonneg (X i : MvPolynomial (Fin m) ℝ)).inter
            (isSemialgebraic_eval_le (X i) (MvPolynomial.C δ₀)) using 1
        ext u; simp
      have hFt_on : IsSemialgebraicOn (fun u (_ : Unit) ↦ F (Fin.cons t u))
          {u : Fin m → ℝ | ∀ i : Fin m, 0 ≤ u i ∧ u i ≤ δ₀} := by
        let φt : (Fin m → ℝ) → Fin (m + 1) → ℝ := fun u ↦ Fin.cons t u
        have hφt : IsSemialgebraicOn φt {u | ∀ i : Fin m, 0 ≤ u i ∧ u i ≤ δ₀} := by
          refine IsSemialgebraicOn.pi hbox_m fun k ↦ ?_
          refine Fin.cases ?_ (fun i ↦ ?_) k
          · exact isSemialgebraicOn_const (fun _ ↦ t) hbox_m
          · convert isSemialgebraicOn_eval
              (fun _ : Unit ↦ (X i : MvPolynomial (Fin m) ℝ)) hbox_m using 1
            funext u _; simp [φt]
        refine hF_on.comp hφt fun u hu k ↦ ?_
        refine Fin.cases ht_box (fun i ↦ hu i) k
      have hor := orthantGermZero_mul_or hδ₀ hFt_on
        (hFG t ht0 (ht.trans_le (min_le_left _ _)))
      refine hor.resolve_left fun hF_t ↦ ?_
      have hdist : dist (0 : Fin 1 → ℝ) (fun _ ↦ t) < ε := by
        rw [dist_pi_lt_iff hε]
        intro i; fin_cases i
        simpa [Real.dist_eq, abs_of_pos ht0] using ht.trans_le (min_le_right _ _)
      have hmem_EF : (fun _ : Fin 1 ↦ t) ∈ EF := by
        refine ⟨⟨ht0, ht.trans_le (min_le_left _ _)⟩, ?_⟩
        change OrthantGermZero (δ₀ := δ₀) fun u : Fin m → ℝ ↦
          F₂' (Sum.elim (fun _ : Fin 1 ↦ t) u)
        refine orthantGermZero_congr (fun u _ ↦ ?_) hF_t
        simp [F₂', F₂, ht_box, Function.comp_def]
      exact not_lt_of_ge (hball _ hmem_EF) hdist

private lemma orthantGermZero_snoc_zero :
    ∀ {m : ℕ} {δ₀ : ℝ} (_hδ₀ : 0 < δ₀) {G : (Fin (m + 1) → ℝ) → ℝ},
      ContinuousOn G {w : Fin (m + 1) → ℝ | ∀ j : Fin (m + 1), 0 ≤ w j ∧ w j ≤ δ₀} →
      OrthantGermZero (δ₀ := δ₀) G →
        OrthantGermZero (δ₀ := δ₀) fun u : Fin m → ℝ ↦ G (Fin.snoc u 0)
  | 0, δ₀, _, G, hcont, ⟨δ, hδ, hδ_le, hG⟩ => by
    change G (Fin.snoc (0 : Fin 0 → ℝ) (0 : ℝ) : Fin 1 → ℝ) = 0
    have hsnoc0 : (Fin.snoc (0 : Fin 0 → ℝ) (0 : ℝ) : Fin 1 → ℝ) = 0 := by
      ext i; fin_cases i; rfl
    rw [hsnoc0]
    let γ : ℝ → Fin 1 → ℝ := fun t _ ↦ t
    have hγ_cont : Continuous γ := continuous_pi fun _ ↦ continuous_id
    have hmem : ∀ t ∈ Icc (0 : ℝ) δ₀, γ t ∈ {w : Fin 1 → ℝ | ∀ j, 0 ≤ w j ∧ w j ≤ δ₀} :=
      fun t ht j ↦ by fin_cases j; exact ht
    have hcomp_cont : ContinuousOn (G ∘ γ) (Icc 0 δ₀) := hcont.comp hγ_cont.continuousOn hmem
    have hsub_Icc : Ioo (0 : ℝ) δ ⊆ Icc 0 δ₀ :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hδ_le)
    have htend0 : Tendsto (G ∘ γ) (𝓝[>] 0) (𝓝 (G (γ 0))) := by
      have ht := (hcomp_cont.continuousWithinAt ⟨le_rfl, hδ_le.trans' hδ.le⟩).tendsto
      rw [← nhdsWithin_Ioo_eq_nhdsGT hδ]
      exact ht.mono_left (nhdsWithin_mono 0 hsub_Icc)
    have hev0 : (G ∘ γ) =ᶠ[𝓝[>] 0] 0 := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hδ]
      refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
      have hγ_eq : γ t = Fin.cons t 0 := by ext i; fin_cases i; rfl
      change G (γ t) = 0
      rw [hγ_eq]
      exact hG t ht.1 ht.2
    have htend_zero : Tendsto (G ∘ γ) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.congr' hev0.symm
    have hγ0 : γ 0 = 0 := by ext i; fin_cases i; rfl
    exact hγ0 ▸ tendsto_nhds_unique htend0 htend_zero
  | m + 1, δ₀, hδ₀, G, hcont, ⟨δ, hδ, hδ_le, hG⟩ => by
    refine ⟨δ, hδ, hδ_le, fun s hs0 hs ↦ ?_⟩
    have hsub_cont : ContinuousOn (fun v : Fin (m + 1) → ℝ ↦ G (Fin.cons s v))
        {v | ∀ j, 0 ≤ v j ∧ v j ≤ δ₀} := by
      refine hcont.comp ((continuous_pi fun k ↦ Fin.cases continuous_const
        (fun i ↦ continuous_apply i) k).continuousOn) fun v hv k ↦ ?_
      refine Fin.cases ⟨hs0.le, hs.le.trans hδ_le⟩ (fun i ↦ hv i) k
    refine orthantGermZero_congr (fun u _ ↦ ?_)
      (orthantGermZero_snoc_zero hδ₀ hsub_cont (hG s hs0 hs))
    congr 1
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp
    · refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · simp
      · rw [Fin.cons_succ, ← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.cons_succ]

private def embedOrthant {d : ℕ} (y₀ : Fin d → ℝ) (k : Fin (d + 1))
    (u : Fin (d - k.1) → ℝ) : Fin d → ℝ :=
  fun i : Fin d ↦
    if h : k.1 ≤ i.1 then y₀ i + u ⟨d - 1 - i.1, by omega⟩ else y₀ i

private lemma embedOrthant_mem_closedBall {d : ℕ} (y₀ : Fin d → ℝ) {r : ℝ} (hr : 0 < r)
    (k : Fin (d + 1)) {u : Fin (d - k.1) → ℝ}
    (hu : ∀ j : Fin (d - k.1), 0 ≤ u j ∧ u j ≤ r / (d + 1)) :
    embedOrthant y₀ k u ∈ WithLp.toLp 2 ⁻¹' Metric.closedBall (WithLp.toLp 2 y₀) r := by
  rw [mem_preimage, Metric.mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) hr.le, EuclideanSpace.norm_sq_eq]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  let δ₀ : ℝ := r / (d + 1)
  have hδ₀ : 0 < δ₀ := by positivity
  have hterm : ∀ i : Fin d, (embedOrthant y₀ k u i - y₀ i) ^ 2 ≤ δ₀ ^ 2 := fun i ↦ by
    dsimp only [embedOrthant]
    split_ifs with h
    · rw [add_sub_cancel_left]
      exact pow_le_pow_left₀ (hu _).1 (hu _).2 2
    · simp [sq_nonneg δ₀]
  calc ∑ i : Fin d, (embedOrthant y₀ k u i - y₀ i) ^ 2
      ≤ ∑ _ : Fin d, δ₀ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (d : ℝ) * δ₀ ^ 2 := by simp
    _ ≤ ((d : ℝ) + 1) ^ 2 * δ₀ ^ 2 := by
      have hd1 : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hd1 (sq_nonneg _)
    _ = r ^ 2 := by dsimp [δ₀]; field_simp [(by positivity : (d : ℝ) + 1 ≠ 0)]

private lemma embedOrthant_castSucc_snoc {d : ℕ} (y₀ : Fin d → ℝ) (k : Fin d)
    (u : Fin (d - k.succ.1) → ℝ) (t : ℝ) :
    embedOrthant y₀ k.castSucc
        (fun j : Fin (d - k.castSucc.1) ↦
          (Fin.snoc u t : Fin ((d - k.succ.1) + 1) → ℝ) ⟨j.1, by simp [Fin.succ]; omega⟩) =
      fun i : Fin d ↦ if i = k then y₀ k + t else embedOrthant y₀ k.succ u i := by
  ext i
  dsimp only [embedOrthant]
  by_cases hik : i = k
  · rw [hik]
    have hle : k.castSucc.1 ≤ k.1 := le_rfl
    simp only [hle, ↓reduceDIte, ↓reduceIte]
    have hidx : (⟨d - 1 - k.1, by simp [Fin.succ]; omega⟩ : Fin ((d - k.succ.1) + 1)) =
        Fin.last (d - k.succ.1) := by
      ext; simp [Fin.succ]; omega
    rw [hidx, Fin.snoc_last]
  · simp only [hik, ↓reduceIte]
    have hval_ne : i.1 ≠ k.1 := fun h ↦ hik (Fin.ext h)
    by_cases hlt : i.1 < k.1
    · have h1 : ¬ k.castSucc.1 ≤ i.1 := by simp; omega
      have h2 : ¬ k.succ.1 ≤ i.1 := by simp [Fin.succ]; omega
      simp only [h1, h2, ↓reduceDIte]
    · have hgt : k.1 < i.1 := by omega
      have h1 : k.castSucc.1 ≤ i.1 := by simp; omega
      have h2 : k.succ.1 ≤ i.1 := by simp [Fin.succ]; omega
      simp only [h1, ↓reduceDIte, h2]
      have hidx : (⟨d - 1 - i.1, by simp [Fin.succ]; omega⟩ : Fin ((d - k.succ.1) + 1)) =
          (⟨d - 1 - i.1, by omega⟩ : Fin (d - k.succ.1)).castSucc := by
        ext; rfl
      rw [hidx, Fin.snoc_castSucc]

private lemma orthantGermZero_finCongr {m₁ m₂ : ℕ} {δ₀ : ℝ} (h : m₁ = m₂)
    {F : (Fin m₂ → ℝ) → ℝ} (hF : OrthantGermZero (δ₀ := δ₀) F) :
    OrthantGermZero (δ₀ := δ₀) fun w : Fin m₁ → ℝ ↦ F (fun j ↦ w ⟨j.1, h ▸ j.2⟩) := by
  subst h
  exact hF

private lemma orthantGermZero_iff_of_eq_zero {m : ℕ} {δ₀ : ℝ} (hm : m = 0)
    (F : (Fin m → ℝ) → ℝ) :
    OrthantGermZero (δ₀ := δ₀) F ↔ F 0 = 0 := by
  subst hm
  rfl

private lemma orthantGermZero_mul_left :
    ∀ {m : ℕ} {δ₀ : ℝ} (g F : (Fin m → ℝ) → ℝ),
      OrthantGermZero (δ₀ := δ₀) F → OrthantGermZero (δ₀ := δ₀) (g * F)
  | 0, _, g, _, hF => by
    simp only [OrthantGermZero, Pi.mul_apply] at hF ⊢
    rw [hF, mul_zero]
  | _ + 1, δ₀, g, _, ⟨δ, hδ, hδ_le, hF⟩ =>
    ⟨δ, hδ, hδ_le, fun t ht0 ht ↦
      orthantGermZero_mul_left (fun u ↦ g (Fin.cons t u)) _ (hF t ht0 ht)⟩

private lemma not_orthantGermZero_last :
    ∀ {m : ℕ} {δ₀ : ℝ}, 0 < δ₀ →
      ¬ OrthantGermZero (m := m + 1) (δ₀ := δ₀) fun w : Fin (m + 1) → ℝ ↦ w (Fin.last m)
  | 0, _, _, ⟨δ, hδ, _, h⟩ => by
    have h0 := h (δ / 2) (half_pos hδ) (half_lt_self hδ)
    simp [OrthantGermZero] at h0
    linarith
  | m + 1, δ₀, hδ₀, ⟨δ, hδ, _, h⟩ => by
    have hsub := h (δ / 2) (half_pos hδ) (half_lt_self hδ)
    have heq : (fun u : Fin (m + 1) → ℝ ↦
        (Fin.cons (δ / 2) u : Fin (m + 2) → ℝ) (Fin.last (m + 1))) =
        fun u : Fin (m + 1) → ℝ ↦ u (Fin.last m) := by
      ext u; simp [← Fin.succ_last]
    rw [heq] at hsub
    exact not_orthantGermZero_last hδ₀ hsub

/-- **Connected-orthant prime chain on Euclidean closed balls (`Fernando--Gamboa 2015`, Thm. 1.2)**:
for any center `y₀ : Fin d → ℝ` and radius `r > 0`, the bounded semialgebraic algebra
`boundedSemialgebraicSubalgebra B _` of the closed Euclidean ball
`B = WithLp.toLp 2 ⁻¹' Metric.closedBall (WithLp.toLp 2 y₀) r` admits a strictly increasing chain
`p : Fin (d + 1) → PrimeSpectrum (boundedSemialgebraicSubalgebra B _)` of `d + 1` prime ideals
terminating at the fixed maximal ideal `(boundedFixedMaximalMap B _ ⟨y₀, _⟩).toPrimeSpectrum`. -/
theorem exists_strictMono_prime_chain_closedBall
    {d : ℕ} (y₀ : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ p : Fin (d + 1) → PrimeSpectrum
        (boundedSemialgebraicSubalgebra
          (WithLp.toLp 2 ⁻¹' Metric.closedBall (WithLp.toLp 2 y₀) r)
          (isSemialgebraic_preimage_toLp_closedBall (WithLp.toLp 2 y₀) r)),
      StrictMono p ∧
        p (Fin.last d) =
          (boundedFixedMaximalMap
            (WithLp.toLp 2 ⁻¹' Metric.closedBall (WithLp.toLp 2 y₀) r)
            (isSemialgebraic_preimage_toLp_closedBall (WithLp.toLp 2 y₀) r)
            ⟨y₀, by simp [hr.le]⟩).toPrimeSpectrum := by
  classical
  let B : Set (Fin d → ℝ) := WithLp.toLp 2 ⁻¹' Metric.closedBall (WithLp.toLp 2 y₀) r
  let hB : IsSemialgebraic B := isSemialgebraic_preimage_toLp_closedBall (WithLp.toLp 2 y₀) r
  let A := boundedSemialgebraicSubalgebra B hB
  let δ₀ : ℝ := r / (d + 1)
  have hδ₀ : 0 < δ₀ := by positivity
  let evalOrth (k : Fin (d + 1)) (f : A) (u : Fin (d - k.1) → ℝ) : ℝ :=
    @dite ℝ (embedOrthant y₀ k u ∈ B) (Classical.propDecidable _)
      (fun hm ↦ f.1 ⟨embedOrthant y₀ k u, hm⟩) (fun _ ↦ 0)
  have hevalOrth_eq : ∀ (k : Fin (d + 1)) (f : A) (u : Fin (d - k.1) → ℝ)
      (hu : ∀ j, 0 ≤ u j ∧ u j ≤ δ₀),
      evalOrth k f u = f.1 ⟨embedOrthant y₀ k u, embedOrthant_mem_closedBall y₀ hr k hu⟩ := by
    intro k f u hu
    dsimp only [evalOrth]
    rw [dite_eq_left (embedOrthant_mem_closedBall y₀ hr k hu)]
  let I : Fin (d + 1) → Ideal A := fun k ↦
    { carrier := {f : A | OrthantGermZero (δ₀ := δ₀) (evalOrth k f)}
      zero_mem' := by
        change OrthantGermZero (δ₀ := δ₀) (evalOrth k 0)
        convert orthantGermZero_zero hδ₀ using 1
        ext u; simp [evalOrth]
      add_mem' := fun {f g} hf hg ↦ by
        change OrthantGermZero (δ₀ := δ₀) (evalOrth k (f + g))
        convert orthantGermZero_add hf hg using 1
        ext u; simp [evalOrth]; split_ifs <;> simp
      smul_mem' := fun c {g} hg ↦ by
        refine orthantGermZero_congr (fun u hu ↦ ?_) (orthantGermZero_mul_left (evalOrth k c) _ hg)
        simp only [Pi.mul_apply, smul_eq_mul, hevalOrth_eq k _ u hu]
        rfl }
  have hI_prime : ∀ k : Fin (d + 1), (I k).IsPrime := fun k ↦ by
    refine ⟨fun htop ↦ ?_, fun {f g} hfg ↦ ?_⟩
    · have h1 : (1 : A) ∈ I k := htop ▸ Submodule.mem_top
      apply orthantGermZero_ne_one hδ₀
      refine orthantGermZero_congr (fun u hu ↦ ?_) h1
      simp [hevalOrth_eq k 1 u hu]
    · have hmul : OrthantGermZero (δ₀ := δ₀) (evalOrth k f * evalOrth k g) := by
        refine orthantGermZero_congr (fun u hu ↦ ?_) hfg
        simp only [Pi.mul_apply, hevalOrth_eq k _ u hu]
        rfl
      let box : Set (Fin (d - k.1) → ℝ) := {u | ∀ j, 0 ≤ u j ∧ u j ≤ δ₀}
      have hbox : IsSemialgebraic box := by
        convert IsSemialgebraic.iInter fun j : Fin (d - k.1) ↦
          (isSemialgebraic_eval_nonneg (X j : MvPolynomial (Fin (d - k.1)) ℝ)).inter
            (isSemialgebraic_eval_le (X j) (MvPolynomial.C δ₀)) using 1
        ext u; simp [box]
      have hemb_on : IsSemialgebraicOn (embedOrthant y₀ k) box := by
        refine IsSemialgebraicOn.pi hbox fun i ↦ ?_
        dsimp only [embedOrthant]
        split_ifs with hi
        · convert isSemialgebraicOn_eval
            (fun _ : Unit ↦ (MvPolynomial.C (y₀ i) + X ⟨d - 1 - i.1, by omega⟩ :
              MvPolynomial (Fin (d - k.1)) ℝ)) hbox using 1
          ext u j; simp
        · exact isSemialgebraicOn_const (fun _ ↦ y₀ i) hbox
      have hf_on : IsSemialgebraicOn (fun u (_ : Unit) ↦ evalOrth k f u) box := by
        refine ((mem_semialgebraicSubalgebra_iff.mp f.2.1).comp hemb_on
          fun u hu ↦ embedOrthant_mem_closedBall y₀ hr k hu).congr fun u hu ↦ ?_
        ext _
        simp only [Function.comp_apply, hevalOrth_eq k f u hu]
        rw [dite_eq_left (embedOrthant_mem_closedBall y₀ hr k hu)]
      exact orthantGermZero_mul_or hδ₀ hf_on hmul
  let p : Fin (d + 1) → PrimeSpectrum A := fun k ↦ ⟨I k, hI_prime k⟩
  refine ⟨p, Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_, ?_⟩
  · refine lt_of_le_of_ne (fun f hf ↦ ?_) (fun heq ↦ ?_)
    · have hdim_eq : d - k.castSucc.1 = (d - k.succ.1) + 1 := by simp [Fin.succ]; omega
      let boxW : Set (Fin (d - k.castSucc.1) → ℝ) := {w | ∀ j, 0 ≤ w j ∧ w j ≤ δ₀}
      have hcontW : ContinuousOn (evalOrth k.castSucc f) boxW := by
        have hemb_cont : Continuous (embedOrthant y₀ k.castSucc) := by
          refine continuous_pi fun i ↦ ?_
          dsimp only [embedOrthant]
          split_ifs
          · exact continuous_const.add (continuous_apply _)
          · exact continuous_const
        have hcomp : Continuous (fun w : boxW ↦
            f.1 ⟨embedOrthant y₀ k.castSucc w.1,
              embedOrthant_mem_closedBall y₀ hr k.castSucc w.2⟩) :=
          f.1.continuous.comp ((hemb_cont.comp continuous_subtype_val).subtype_mk _)
        rw [continuousOn_iff_continuous_domRestrict]
        refine hcomp.congr fun w ↦ ?_
        exact (hevalOrth_eq k.castSucc f w.1 w.2).symm
      let G_k : (Fin ((d - k.succ.1) + 1) → ℝ) → ℝ :=
        fun w ↦ evalOrth k.castSucc f (fun j ↦ w ⟨j.1, hdim_eq ▸ j.2⟩)
      have hcontW_k : ContinuousOn G_k
          {w : Fin ((d - k.succ.1) + 1) → ℝ | ∀ j, 0 ≤ w j ∧ w j ≤ δ₀} := by
        refine hcontW.comp (continuous_pi fun j ↦ continuous_apply _).continuousOn
          fun w hw j ↦ hw ⟨j.1, hdim_eq ▸ j.2⟩
      have hf_germ_k : OrthantGermZero (δ₀ := δ₀) G_k :=
        orthantGermZero_finCongr hdim_eq.symm hf
      have hsnoc := orthantGermZero_snoc_zero hδ₀ hcontW_k hf_germ_k
      refine orthantGermZero_congr (fun u hu ↦ ?_) hsnoc
      let snoc0 : Fin (d - k.castSucc.1) → ℝ :=
        fun j ↦ (Fin.snoc u (0 : ℝ) : Fin ((d - k.succ.1) + 1) → ℝ) ⟨j.1, hdim_eq ▸ j.2⟩
      have hu_box : ∀ j : Fin (d - k.castSucc.1), 0 ≤ snoc0 j ∧ snoc0 j ≤ δ₀ := fun j ↦ by
        dsimp only [snoc0]
        refine Fin.lastCases ?_ (fun i ↦ ?_) (⟨j.1, hdim_eq ▸ j.2⟩ : Fin ((d - k.succ.1) + 1))
        · simp [hδ₀.le]
        · simpa using hu i
      change G_k (Fin.snoc u 0) = evalOrth k.succ f u
      change evalOrth k.castSucc f snoc0 = evalOrth k.succ f u
      rw [hevalOrth_eq k.castSucc f snoc0 hu_box, hevalOrth_eq k.succ f u hu]
      congr 1
      ext i
      have hsnoc_eq := congrFun (embedOrthant_castSucc_snoc y₀ k u 0) i
      refine hsnoc_eq.trans ?_
      by_cases hik : i = k
      · rw [hik]
        dsimp only [embedOrthant]
        simp
      · simp [hik]
    · have hgk_mem : (⟨fun x : ↥B ↦ x.1 k - y₀ k,
          (continuous_apply k |>.comp continuous_subtype_val).sub continuous_const⟩ : C(↥B, ℝ)) ∈
          boundedSemialgebraicSubalgebra B hB := by
        rw [mem_boundedSemialgebraicSubalgebra_iff_bdd]
        refine ⟨?_, r, fun x ↦ ?_⟩
        · convert eval_mem_semialgebraicSubalgebra hB
            (X k - MvPolynomial.C (y₀ k) : MvPolynomial (Fin d) ℝ) using 1
          ext x; simp
        · have hxB : dist (WithLp.toLp 2 x.1) (WithLp.toLp 2 y₀) ≤ r := x.2
          rw [dist_eq_norm, EuclideanSpace.norm_eq] at hxB
          have hsq : ‖x.1 k - y₀ k‖ ^ 2 ≤ ∑ i : Fin d, ‖x.1 i - y₀ i‖ ^ 2 :=
            Finset.single_le_sum (f := fun i : Fin d ↦ ‖x.1 i - y₀ i‖ ^ 2)
              (fun i _ ↦ sq_nonneg _) (Finset.mem_univ k)
          rw [Real.norm_eq_abs] at hsq
          have hle_sqrt : |x.1 k - y₀ k| ≤ Real.sqrt (∑ i : Fin d, ‖x.1 i - y₀ i‖ ^ 2) :=
            Real.le_sqrt_of_sq_le hsq
          exact hle_sqrt.trans hxB
      let gk : A := ⟨_, hgk_mem⟩
      have hgk_succ : gk ∈ I k.succ := by
        change OrthantGermZero (δ₀ := δ₀) (evalOrth k.succ gk)
        refine orthantGermZero_congr (fun u hu ↦ ?_) (orthantGermZero_zero hδ₀)
        rw [hevalOrth_eq k.succ gk u hu]
        dsimp only [gk, embedOrthant]
        have hnot : ¬ k.succ.1 ≤ k.1 := by simp [Fin.succ]
        change (0 : ℝ) = (if h : k.succ.1 ≤ k.1 then
            y₀ k + u ⟨d - 1 - k.1, by omega⟩ else y₀ k) - y₀ k
        rw [dite_eq_right_iff.mpr fun h ↦ absurd h hnot, sub_self]
      have hgk_cast : gk ∈ I k.castSucc := by
        have hmem_p : gk ∈ (p k.succ).asIdeal := hgk_succ
        rw [← heq] at hmem_p
        exact hmem_p
      apply not_orthantGermZero_last (m := d - k.succ.1) hδ₀
      have hdim_eq : d - k.castSucc.1 = (d - k.succ.1) + 1 := by simp [Fin.succ]; omega
      have hgk_germ : OrthantGermZero (δ₀ := δ₀)
          (fun w : Fin ((d - k.succ.1) + 1) → ℝ ↦
            evalOrth k.castSucc gk (fun j ↦ w ⟨j.1, hdim_eq ▸ j.2⟩)) :=
        orthantGermZero_finCongr hdim_eq.symm hgk_cast
      refine orthantGermZero_congr (fun w hw ↦ ?_) hgk_germ
      have hw' : ∀ j : Fin (d - k.castSucc.1),
          0 ≤ (fun j : Fin (d - k.castSucc.1) ↦ w ⟨j.1, hdim_eq ▸ j.2⟩) j ∧
            (fun j : Fin (d - k.castSucc.1) ↦ w ⟨j.1, hdim_eq ▸ j.2⟩) j ≤ δ₀ :=
        fun j ↦ hw ⟨j.1, hdim_eq ▸ j.2⟩
      rw [hevalOrth_eq k.castSucc gk _ hw']
      have hle : k.castSucc.1 ≤ k.1 := le_rfl
      have hlast : (⟨d - 1 - k.1, by simp [Fin.succ]; omega⟩ : Fin ((d - k.succ.1) + 1)) =
          Fin.last (d - k.succ.1) := by
        ext; simp [Fin.succ]; omega
      simp only [gk, ContinuousMap.coe_mk, embedOrthant, hle, ↓reduceDIte,
        add_sub_cancel_left, hlast]
  · ext f
    change OrthantGermZero (δ₀ := δ₀) (evalOrth (Fin.last d) f) ↔
      f.1 ⟨y₀, by simp [B, hr.le]⟩ = 0
    have hempty : ∀ j : Fin (d - (Fin.last d).1),
        0 ≤ (0 : Fin (d - (Fin.last d).1) → ℝ) j ∧
          (0 : Fin (d - (Fin.last d).1) → ℝ) j ≤ δ₀ := fun j ↦ by
      have hj := j.2; simp only [Fin.val_last] at hj; omega
    have hgerm0 : OrthantGermZero (δ₀ := δ₀) (evalOrth (Fin.last d) f) ↔
        evalOrth (Fin.last d) f 0 = 0 :=
      orthantGermZero_iff_of_eq_zero (by simp) _
    rw [hgerm0, hevalOrth_eq (Fin.last d) f 0 hempty]
    have hlast : embedOrthant y₀ (Fin.last d) 0 = y₀ := by
      ext i
      dsimp only [embedOrthant]
      have hnot : ¬ (Fin.last d).1 ≤ i.1 := by simp only [Fin.val_last]; omega
      exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot
    simp [hlast]

end ClosedBallPrimeChain

/-! ### 2. Cylindrical algebraic cell pullback and Krull dimension equality -/

section KrullDimensionEquality

private noncomputable def cellCompactEquivClosedBall {n d : ℕ} {E : Set (Fin n → ℝ)}
    {ι : Fin d → Fin n}
    (hπ : IsOpenEmbedding fun x : E ↦ x.1 ∘ ι)
    {B : Set (Fin d → ℝ)} (hBsub : B ⊆ Set.range fun x : E ↦ x.1 ∘ ι) :
    ↥(Subtype.val '' ((fun x : E ↦ x.1 ∘ ι) ⁻¹' B)) ≃ₜ ↥B :=
  (Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm.trans
    (hπ.isEmbedding.homeomorphOfSubsetRange hBsub)

private noncomputable def boundedSemialgebraicAlgEquivOfCellBall {n d : ℕ}
    {E K : Set (Fin n → ℝ)} (hK : IsSemialgebraic K)
    {ι : Fin d → Fin n}
    (hπ : IsOpenEmbedding fun x : E ↦ x.1 ∘ ι)
    {B : Set (Fin d → ℝ)} (hB : IsSemialgebraic B)
    (hBsub : B ⊆ Set.range fun x : E ↦ x.1 ∘ ι)
    (hKeq : K = Subtype.val '' ((fun x : E ↦ x.1 ∘ ι) ⁻¹' B)) :
    boundedSemialgebraicSubalgebra K hK ≃ₐ[ℝ] boundedSemialgebraicSubalgebra B hB := by
  let e : ↥K ≃ₜ ↥B :=
    (Homeomorph.setCongr hKeq).trans (cellCompactEquivClosedBall hπ hBsub)
  have he_apply : ∀ x : ↥K, (e x).1 = x.1 ∘ ι := fun x ↦ by
    let y : ↥(Subtype.val '' ((fun x : E ↦ x.1 ∘ ι) ⁻¹' B)) := Homeomorph.setCongr hKeq x
    let z : ↥((fun x : E ↦ x.1 ∘ ι) ⁻¹' B) :=
      (Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm y
    have hyz : z.1.1 = y.1 :=
      congrArg Subtype.val ((Topology.IsEmbedding.subtypeVal.homeomorphImage _).apply_symm_apply y)
    change (hπ.isEmbedding.homeomorphOfSubsetRange hBsub z).1 = x.1 ∘ ι
    rw [Topology.IsEmbedding.homeomorphOfSubsetRange_apply_coe, hyz]
    rfl
  have he_on : IsSemialgebraicOn (fun x : Fin n → ℝ ↦ x ∘ ι) K := by
    refine IsSemialgebraicOn.pi hK fun j ↦ ?_
    convert isSemialgebraicOn_eval (fun _ : Unit ↦ (X (ι j) : MvPolynomial (Fin n) ℝ)) hK using 1
    ext x _; simp
  have he_inv_on : IsSemialgebraicOn (fun y : Fin d → ℝ ↦
      @dite (Fin n → ℝ) (y ∈ B) (Classical.propDecidable _)
        (fun hy ↦ (e.symm ⟨y, hy⟩).1) (fun _ ↦ 0)) B := by
    have hgraph : (Equiv.sumArrowEquivProdArrow (Fin d) (Fin n) ℝ ⁻¹'
        B.graphOn fun y : Fin d → ℝ ↦
          @dite (Fin n → ℝ) (y ∈ B) (Classical.propDecidable _)
            (fun hy ↦ (e.symm ⟨y, hy⟩).1) (fun _ ↦ 0)) =
        (fun z : Fin n → ℝ ↦ Sum.elim (z ∘ ι) z) '' K := by
      ext w
      simp only [mem_preimage_sumArrowEquivProdArrow_graphOn, mem_image]
      constructor
      · rintro ⟨hyB, hw⟩
        refine ⟨(e.symm ⟨w ∘ Sum.inl, hyB⟩).1, (e.symm ⟨w ∘ Sum.inl, hyB⟩).2, ?_⟩
        ext (i | i)
        · have happ := congrFun (congrArg Subtype.val (e.apply_symm_apply ⟨w ∘ Sum.inl, hyB⟩)) i
          rw [he_apply] at happ
          simpa using happ
        · have hw' := congrFun hw i
          dsimp only [Sum.elim_inr, Function.comp_apply] at hw'
          rwa [dite_eq_left_of_eq_true (eq_true hyB)] at hw'
      · rintro ⟨x, hxK, rfl⟩
        have hyB : x ∘ ι ∈ B := by
          have := (e ⟨x, hxK⟩).2
          rwa [he_apply] at this
        refine ⟨hyB, ?_⟩
        rw [Sum.elim_comp_inl, Sum.elim_comp_inr, dite_eq_left hyB]
        have hsymm : e.symm ⟨x ∘ ι, hyB⟩ = ⟨x, hxK⟩ := by
          have heq : (⟨x ∘ ι, hyB⟩ : ↥B) = e ⟨x, hxK⟩ := by
            ext1; exact (he_apply ⟨x, hxK⟩).symm
          rw [heq, e.symm_apply_apply]
        exact congrArg Subtype.val hsymm
    have hK_img : IsSemialgebraic ((fun z : Fin n → ℝ ↦ Sum.elim (z ∘ ι) z) '' K) := by
      refine (IsSemialgebraicOn.pi hK fun j ↦ ?_).isSemialgebraic_image
      cases j with
      | inl i =>
        convert isSemialgebraicOn_eval (fun _ : Unit ↦ (X (ι i) : MvPolynomial (Fin n) ℝ)) hK
          using 1
        ext x _; simp
      | inr i =>
        convert isSemialgebraicOn_eval (fun _ : Unit ↦ (X i : MvPolynomial (Fin n) ℝ)) hK
          using 1
        ext x _; simp
    rw [isSemialgebraicOn_iff_graph, hgraph]
    exact hK_img
  refine
    { toFun := fun f ↦ ⟨f.1.comp ⟨e.symm, e.symm.continuous⟩, by
        rw [mem_boundedSemialgebraicSubalgebra_iff_bdd]
        refine ⟨?_, ?_⟩
        · have hf_on := mem_semialgebraicSubalgebra_iff.mp f.2.1
          refine (hf_on.comp he_inv_on fun y hyB ↦ ?_).congr fun y hyB ↦ ?_
          · rw [dite_eq_left_of_eq_true (eq_true hyB)]; exact (e.symm ⟨y, hyB⟩).2
          · ext _
            simp only [Function.comp_apply, ContinuousMap.comp_apply]
            rw [dite_eq_left_of_eq_true (eq_true hyB),
              dite_eq_left_of_eq_true (eq_true hyB),
              dite_eq_left_of_eq_true (eq_true (e.symm ⟨y, hyB⟩).2)]
            rfl
        · obtain ⟨C, hC⟩ := (mem_boundedSemialgebraicSubalgebra_iff_bdd.mp f.2).2
          exact ⟨C, fun y ↦ hC (e.symm y)⟩⟩
      invFun := fun g ↦ ⟨g.1.comp ⟨e, e.continuous⟩, by
        rw [mem_boundedSemialgebraicSubalgebra_iff_bdd]
        refine ⟨?_, ?_⟩
        · have hg_on := mem_semialgebraicSubalgebra_iff.mp g.2.1
          refine (hg_on.comp he_on fun x hx ↦ ?_).congr fun x hx ↦ ?_
          · have := (e ⟨x, hx⟩).2; rwa [he_apply] at this
          · ext _
            have hyB : x ∘ ι ∈ B := by
              have := (e ⟨x, hx⟩).2
              rwa [he_apply] at this
            simp only [Function.comp_apply, hx, hyB, ↓reduceDIte, ContinuousMap.comp_apply]
            congr 1
            ext1
            exact (he_apply ⟨x, hx⟩).symm
        · obtain ⟨C, hC⟩ := (mem_boundedSemialgebraicSubalgebra_iff_bdd.mp g.2).2
          exact ⟨C, fun x ↦ hC (e x)⟩⟩
      left_inv := fun f ↦ Subtype.ext (ContinuousMap.ext fun x ↦ by simp)
      right_inv := fun g ↦ Subtype.ext (ContinuousMap.ext fun y ↦ by simp)
      map_mul' := fun f₁ f₂ ↦ Subtype.ext (ContinuousMap.ext fun y ↦ rfl)
      map_add' := fun f₁ f₂ ↦ Subtype.ext (ContinuousMap.ext fun y ↦ rfl)
      commutes' := fun r ↦ Subtype.ext (ContinuousMap.ext fun y ↦ rfl) }

/-- **Prime chain existence at full semialgebraic dimension (`Fernando--Gamboa 2015`, Thm. 1.2)**:
for any nonempty semialgebraic subset `X ⊆ Fin n → ℝ` with `TauCeti.semialgebraicDim X = d`, there
exist a point `x : ↥X` and a strictly increasing chain `p : Fin (d + 1) → PrimeSpectrum
(boundedSemialgebraicSubalgebra X hX)` of `d + 1` prime ideals terminating at the fixed maximal
ideal `(boundedFixedMaximalMap X hX x).toPrimeSpectrum`. -/
theorem exists_strictMono_prime_chain_boundedSemialgebraicSubalgebra
    {n d : ℕ} {X : Set (Fin n → ℝ)} (hX : IsSemialgebraic X)
    (hd : TauCeti.semialgebraicDim X = d) :
    ∃ (x : ↥X) (p : Fin (d + 1) → PrimeSpectrum (boundedSemialgebraicSubalgebra X hX)),
      StrictMono p ∧ p (Fin.last d) = (boundedFixedMaximalMap X hX x).toPrimeSpectrum := by
  classical
  have hne : X.Nonempty := nonempty_iff_ne_empty.mpr fun hempty ↦ by
    rw [hempty, TauCeti.semialgebraicDim_empty] at hd
    exact WithBot.bot_ne_coe hd
  obtain ⟨𝒞, h𝒞, hsub⟩ := hX.exists_isCAD_subset_or_disjoint
  have h𝒞ne : {E ∈ 𝒞 | E ⊆ X}.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨E, hE𝒞, hxE⟩ := h𝒞.sUnion_sep_subset hsub ▸ hx
    exact ⟨E, hE𝒞⟩
  have h𝒞fin : ({E ∈ 𝒞 | E ⊆ X} : Set (Set (Fin n → ℝ))).Finite :=
    h𝒞.finite.subset (sep_subset _ _)
  have := h𝒞fin.to_subtype
  have := h𝒞ne.to_subtype
  obtain ⟨E_sub, hE_max⟩ := Finite.ciSup_mem
    (fun E : {E ∈ 𝒞 | E ⊆ X} ↦ TauCeti.semialgebraicDim E.1)
  have hE𝒞 : E_sub.1 ∈ 𝒞 := E_sub.2.1
  have hEX : E_sub.1 ⊆ X := E_sub.2.2
  have hEdim : TauCeti.semialgebraicDim E_sub.1 = d := by
    rw [← hd, h𝒞.semialgebraicDim_eq_iSup hsub, iSup_subtype']
    exact hE_max
  obtain ⟨d', ι, _, hπ⟩ := h𝒞.exists_injective_isOpenEmbedding_comp hE𝒞
  obtain ⟨x₀, hx₀E⟩ := (h𝒞.isConnected hE𝒞).nonempty
  have hdd' : d = d' := by
    have h1 := TauCeti.semialgebraicDim_eq_of_isOpenEmbedding ⟨x₀, hx₀E⟩ hπ
    rw [hEdim] at h1
    exact ENat.natCast_inj.mp (WithBot.coe_injective h1)
  subst hdd'
  let π : E_sub.1 → Fin d → ℝ := fun x ↦ x.1 ∘ ι
  let y₀ : Fin d → ℝ := π ⟨x₀, hx₀E⟩
  have hopen_range : IsOpen (Set.range π) := hπ.isOpen_range
  have hy₀_mem : WithLp.toLp 2 y₀ ∈ (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm '' Set.range π :=
    ⟨y₀, ⟨⟨x₀, hx₀E⟩, rfl⟩, rfl⟩
  have hopen_lp : IsOpen ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm '' Set.range π) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.toHomeomorph.isOpenMap
      _ hopen_range
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_lp _ hy₀_mem
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  let B : Set (Fin d → ℝ) := WithLp.toLp 2 ⁻¹' Metric.closedBall (WithLp.toLp 2 y₀) r
  have hB : IsSemialgebraic B := isSemialgebraic_preimage_toLp_closedBall (WithLp.toLp 2 y₀) r
  have hBsub : B ⊆ Set.range π := by
    intro y hy
    have hlt : dist (WithLp.toLp 2 y) (WithLp.toLp 2 y₀) < ε :=
      lt_of_le_of_lt hy (half_lt_self hε)
    obtain ⟨y', hy', heq⟩ := hball hlt
    have : y' = y := congrArg (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) heq
    rwa [← this]
  let K : Set (Fin n → ℝ) := Subtype.val '' (π ⁻¹' B)
  have hKeq : K = E_sub.1 ∩ (fun x : Fin n → ℝ ↦ x ∘ ι) ⁻¹' B := by
    ext x
    simp only [K, π, mem_image, mem_preimage, mem_inter_iff]
    constructor
    · rintro ⟨⟨z, hzE⟩, hzB, rfl⟩; exact ⟨hzE, hzB⟩
    · rintro ⟨hxE, hxB⟩; exact ⟨⟨x, hxE⟩, hxB, rfl⟩
  have hK : IsSemialgebraic K := by
    rw [hKeq]
    refine (h𝒞.isSemialgebraic hE𝒞).inter ?_
    convert hB.preimage_eval fun j ↦ (MvPolynomial.X (ι j) : MvPolynomial (Fin n) ℝ) using 2
    ext x; simp
  have hKX : K ⊆ X := by
    rintro _ ⟨z, _, rfl⟩; exact hEX z.2
  let φ_lp := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.toHomeomorph
  have hBcompact : IsCompact B := φ_lp.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have : CompactSpace ↥B := isCompact_iff_compactSpace.mp hBcompact
  let eKB := cellCompactEquivClosedBall hπ hBsub
  have hKeq_range : K = Set.range fun y : ↥B ↦ (eKB.symm y).1 := by
    ext x
    simp only [K, mem_image, mem_range]
    constructor
    · rintro ⟨z, hzB, rfl⟩
      refine ⟨⟨π z, hzB⟩, ?_⟩
      have heKB_z : eKB ⟨z.1, ⟨z, hzB, rfl⟩⟩ = ⟨π z, hzB⟩ := by
        let w : ↥(π ⁻¹' B) :=
          (Topology.IsEmbedding.subtypeVal.homeomorphImage (π ⁻¹' B)).symm ⟨z.1, ⟨z, hzB, rfl⟩⟩
        have hw_val : w.1.1 = z.1 := by
          have happ := (Topology.IsEmbedding.subtypeVal.homeomorphImage (π ⁻¹' B)).apply_symm_apply
            ⟨z.1, ⟨z, hzB, rfl⟩⟩
          exact congrArg (Subtype.val : ↥K → Fin n → ℝ) happ
        ext1
        change (hπ.isEmbedding.homeomorphOfSubsetRange hBsub w).1 = π z
        rw [Topology.IsEmbedding.homeomorphOfSubsetRange_apply_coe]
        exact congrArg (fun u : Fin n → ℝ ↦ u ∘ ι) hw_val
      rw [← heKB_z]
      exact congrArg Subtype.val (eKB.symm_apply_apply ⟨z.1, ⟨z, hzB, rfl⟩⟩)
    · rintro ⟨y, rfl⟩
      exact (eKB.symm y).2
  have hKcompact : IsCompact K := by
    rw [hKeq_range]
    exact isCompact_range (continuous_subtype_val.comp eKB.symm.continuous)
  have hKclosed : IsClosed (Subtype.val ⁻¹' K : Set ↥X) :=
    hKcompact.isClosed.preimage continuous_subtype_val
  have hx₀K : x₀ ∈ K := ⟨⟨x₀, hx₀E⟩, by
    change y₀ ∈ B
    simp [B, y₀, hr.le], rfl⟩
  let φKB := boundedSemialgebraicAlgEquivOfCellBall hK hπ hB hBsub rfl
  obtain ⟨pB, hpB_mono, hpB_last⟩ := exists_strictMono_prime_chain_closedBall y₀ hr
  let pK : Fin (d + 1) → PrimeSpectrum (boundedSemialgebraicSubalgebra K hK) :=
    fun k ↦ PrimeSpectrum.comap φKB.toRingHom (pB k)
  have hpK_mono : StrictMono pK := fun i j hij ↦ by
    have hlt := hpB_mono hij
    refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq ↦ hlt.ne ?_
    ext f
    have hmem := Ideal.ext_iff.mp (congrArg PrimeSpectrum.asIdeal heq) (φKB.symm f)
    simpa [pK] using hmem
  have hpK_last : pK (Fin.last d) = (boundedFixedMaximalMap K hK ⟨x₀, hx₀K⟩).toPrimeSpectrum := by
    ext f
    have hmem := Ideal.ext_iff.mp (congrArg PrimeSpectrum.asIdeal hpB_last) (φKB f)
    have hφ_eval : (φKB f).1 ⟨y₀, by simp [B, hr.le]⟩ = f.1 ⟨x₀, hx₀K⟩ := by
      let e : ↥K ≃ₜ ↥B :=
        (Homeomorph.setCongr rfl).trans (cellCompactEquivClosedBall hπ hBsub)
      have he_x₀ : e ⟨x₀, hx₀K⟩ = ⟨y₀, by simp [B, hr.le]⟩ := by
        let z : ↥((fun x : E_sub.1 ↦ x.1 ∘ ι) ⁻¹' B) :=
          (Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm ⟨x₀, hx₀K⟩
        have hz_val : z.1.1 = x₀ := by
          have happ := (Topology.IsEmbedding.subtypeVal.homeomorphImage _).apply_symm_apply
            ⟨x₀, hx₀K⟩
          exact congrArg Subtype.val happ
        ext1
        change (hπ.isEmbedding.homeomorphOfSubsetRange hBsub z).1 = y₀
        rw [Topology.IsEmbedding.homeomorphOfSubsetRange_apply_coe, hz_val]
      change f.1 (e.symm ⟨y₀, by simp [B, hr.le]⟩) = f.1 ⟨x₀, hx₀K⟩
      rw [← he_x₀, e.symm_apply_apply]
    simpa [pK, boundedFixedMaximalMap_asIdeal, mem_fixedMaximalIdeal_iff, hφ_eval] using hmem
  let res := restrictBoundedSemialgebraicHom hX hK hKX
  have hres_surj : Function.Surjective res :=
    restrictBoundedSemialgebraic_surjective hX hK hKX hKclosed
  let pX : Fin (d + 1) → PrimeSpectrum (boundedSemialgebraicSubalgebra X hX) :=
    fun k ↦ PrimeSpectrum.comap res.toRingHom (pK k)
  refine ⟨⟨x₀, hEX hx₀E⟩, pX, fun i j hij ↦ ?_, ?_⟩
  · have hlt := hpK_mono hij
    refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq ↦ hlt.ne ?_
    have hmap := congrArg (Ideal.map res.toRingHom) (congrArg PrimeSpectrum.asIdeal heq)
    change Ideal.map res.toRingHom (Ideal.comap res.toRingHom (pK i).asIdeal) =
      Ideal.map res.toRingHom (Ideal.comap res.toRingHom (pK j).asIdeal) at hmap
    rw [Ideal.map_comap_of_surjective res.toRingHom hres_surj,
      Ideal.map_comap_of_surjective res.toRingHom hres_surj] at hmap
    exact PrimeSpectrum.ext hmap
  · ext f
    have hmem := Ideal.ext_iff.mp (congrArg PrimeSpectrum.asIdeal hpK_last) (res f)
    simpa [pX, boundedFixedMaximalMap_asIdeal, mem_fixedMaximalIdeal_iff, res,
      restrictBoundedSemialgebraicHom_apply] using hmem

/-- **Krull dimension of `𝒮*(X)` (`Fernando--Gamboa 2015`, Thm. 1.1)**: for every semialgebraic
subset `X ⊆ Fin n → ℝ`, the Krull dimension of the bounded continuous semialgebraic algebra
`boundedSemialgebraicSubalgebra X hX` equals `TauCeti.semialgebraicDim X`. -/
theorem ringKrullDim_boundedSemialgebraicSubalgebra_eq
    {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsSemialgebraic X) :
    ringKrullDim (boundedSemialgebraicSubalgebra X hX) = TauCeti.semialgebraicDim X := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · have : Subsingleton (boundedSemialgebraicSubalgebra (∅ : Set (Fin n → ℝ)) hX) :=
      ⟨fun f g ↦ Subtype.ext (ContinuousMap.ext fun x ↦ x.2.elim)⟩
    rw [ringKrullDim_eq_bot_of_subsingleton, TauCeti.semialgebraicDim_empty]
  · obtain ⟨d, _, hd⟩ := TauCeti.exists_natCast_eq_semialgebraicDim hne
    refine le_antisymm (ringKrullDim_boundedSemialgebraicSubalgebra_le hX) ?_
    rw [hd]
    obtain ⟨_, p, hp_mono, _⟩ := exists_strictMono_prime_chain_boundedSemialgebraicSubalgebra hX hd
    have hlen : (d : WithBot ℕ∞) ≤ ringKrullDim (boundedSemialgebraicSubalgebra X hX) := by
      let s : LTSeries (PrimeSpectrum (boundedSemialgebraicSubalgebra X hX)) :=
        { length := d
          toFun := p
          step := fun _ ↦ hp_mono Fin.castSucc_lt_succ }
      exact le_iSup (fun t : LTSeries (PrimeSpectrum (boundedSemialgebraicSubalgebra X hX)) ↦
        (t.length : WithBot ℕ∞)) s
    exact hlen

/-- Krull dimension of `𝒮*(ℝⁿ)` equals `n`. -/
theorem ringKrullDim_boundedSemialgebraicSubalgebra_univ (n : ℕ) :
    ringKrullDim
      (boundedSemialgebraicSubalgebra (Set.univ : Set (Fin n → ℝ)) isSemialgebraic_univ) = n := by
  rw [ringKrullDim_boundedSemialgebraicSubalgebra_eq, TauCeti.semialgebraicDim_univ]

end KrullDimensionEquality

/-! ### 3. Domain-authentic witnesses -/

section KrullDimensionWitnesses

/-- On `ℝ¹`, `ringKrullDim (boundedSemialgebraicSubalgebra Set.univ _) = 1`. -/
theorem ringKrullDim_boundedSemialgebraicSubalgebra_univ_finOne :
    ringKrullDim
      (boundedSemialgebraicSubalgebra (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ) = 1 := by
  simpa using ringKrullDim_boundedSemialgebraicSubalgebra_univ 1

/-- On the singleton `{0} ⊆ ℝ¹`, `ringKrullDim (boundedSemialgebraicSubalgebra {0} _) = 0`. -/
theorem ringKrullDim_boundedSemialgebraicSubalgebra_singleton :
    let h0 : IsSemialgebraic ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) :=
      by convert isSemialgebraic_eval_eq_zero (X 0 : MvPolynomial (Fin 1) ℝ) using 1
         ext x; simp [funext_iff]
    ringKrullDim (boundedSemialgebraicSubalgebra ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) h0) = 0 := by
  intro h0
  rw [ringKrullDim_boundedSemialgebraicSubalgebra_eq, TauCeti.semialgebraicDim_singleton]

end KrullDimensionWitnesses

end Semialgebraic
