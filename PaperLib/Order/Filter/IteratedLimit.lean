module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Separation.Regular

import Mathlib.Topology.Algebra.Ring.Real

/-!
# Iterated Limits from Product-Filter Convergence

This module establishes the passage from joint convergence along a product filter
$\mathcal{F} \times \mathcal{G}$ to iterated filter convergence in regular topological spaces,
together with specialization to upper-ray filters on preorders and commutation of iterated
`Filter.limUnder` limits in Hausdorff regular spaces.

## Main declarations

- `Filter.tendsto_of_tendsto_prod`, `Filter.tendsto_of_tendsto_prod_left`: passage from joint
  convergence along $\mathcal{F} \times \mathcal{G}$ to outer convergence along $\mathcal{G}$ or
  $\mathcal{F}$ in a regular topological space.
- `Filter.tendsto_limUnder_of_tendsto_prod`, `Filter.tendsto_limUnder_of_tendsto_prod_left`:
  convergence of parameterized `Filter.limUnder` inner limits in a nonempty regular space.
- `Filter.tendsto_iterated_of_tendsto_prod_atTop`,
  `Filter.tendsto_iterated_of_tendsto_prod_atTop_left`: specialization to product `Filter.atTop`
  filters on preorders.
- `Filter.limUnder_limUnder_of_tendsto_prod`, `Filter.limUnder_limUnder_of_tendsto_prod_left`,
  `Filter.limUnder_limUnder_comm_of_tendsto_prod`: evaluation and commutation of iterated
  `Filter.limUnder` limits in nonempty Hausdorff regular spaces.
- `Filter.exists_tendsto_prod_atTop_limUnder_comm_real`: non-vacuity witness on $\mathbb{R}$ over
  $\mathbb{N} \times \mathbb{N}$ along `atTop ×ˢ atTop` verifying active hypothesis satisfaction
  and iterated limit commutation.
-/

@[expose] public section

section RegularIteratedLimits

namespace Filter

open Topology

variable {ι κ α : Type*} [TopologicalSpace α] [RegularSpace α]

/-- Let $X$ be a regular topological space and let $\mathcal{F}, \mathcal{G}$ be filters on index
sets $I, J$ with $\mathcal{F}$ non-trivial. If $f : I \times J \to X$ converges to $L$ along
$\mathcal{F} \times \mathcal{G}$ and $i \mapsto f(i, j)$ converges to $g(j)$ along $\mathcal{F}$
for $\mathcal{G}$-eventually all $j \in J$, then $g$ converges to $L$ along $\mathcal{G}$. -/
theorem tendsto_of_tendsto_prod {la : Filter ι} {lb : Filter κ} [la.NeBot]
    {f : ι × κ → α} {g : κ → α} {L : α}
    (hf : Tendsto f (la ×ˢ lb) (𝓝 L))
    (hg : ∀ᶠ j in lb, Tendsto (fun i ↦ f (i, j)) la (𝓝 (g j))) :
    Tendsto g lb (𝓝 L) := by
  rw [(closed_nhds_basis L).tendsto_right_iff]
  rintro s ⟨hs_nhds, hs_closed⟩
  have hprod : ∀ᶠ p : κ × ι in lb ×ˢ la, f (p.2, p.1) ∈ s :=
    (hf.comp (tendsto_snd.prodMk tendsto_fst)).eventually hs_nhds
  filter_upwards [hprod.curry, hg] with j hj hgj
  exact hs_closed.mem_of_tendsto hgj hj

/-- Let $X$ be a regular topological space and let $\mathcal{F}, \mathcal{G}$ be filters on index
sets $I, J$ with $\mathcal{G}$ non-trivial. If $f : I \times J \to X$ converges to $L$ along
$\mathcal{F} \times \mathcal{G}$ and $j \mapsto f(i, j)$ converges to $h(i)$ along $\mathcal{G}$
for $\mathcal{F}$-eventually all $i \in I$, then $h$ converges to $L$ along $\mathcal{F}$. -/
theorem tendsto_of_tendsto_prod_left {la : Filter ι} {lb : Filter κ} [lb.NeBot]
    {f : ι × κ → α} {h : ι → α} {L : α}
    (hf : Tendsto f (la ×ˢ lb) (𝓝 L))
    (hh : ∀ᶠ i in la, Tendsto (fun j ↦ f (i, j)) lb (𝓝 (h i))) :
    Tendsto h la (𝓝 L) :=
  tendsto_of_tendsto_prod (f := fun p : κ × ι ↦ f (p.2, p.1))
    (hf.comp (tendsto_snd.prodMk tendsto_fst)) hh

/-- Let $X$ be a non-empty regular topological space and let $\mathcal{F}, \mathcal{G}$ be filters
on index sets $I, J$ with $\mathcal{F}$ non-trivial. If $f : I \times J \to X$ converges to $L$
along $\mathcal{F} \times \mathcal{G}$ and $i \mapsto f(i, j)$ converges along $\mathcal{F}$ for
$\mathcal{G}$-eventually all $j \in J$, then $j \mapsto \lim_{i \to \mathcal{F}} f(i, j)$ converges
to $L$ along $\mathcal{G}$. -/
theorem tendsto_limUnder_of_tendsto_prod [Nonempty α] {la : Filter ι} {lb : Filter κ} [la.NeBot]
    {f : ι × κ → α} {L : α}
    (hf : Tendsto f (la ×ˢ lb) (𝓝 L))
    (hg : ∀ᶠ j in lb, ∃ y, Tendsto (fun i ↦ f (i, j)) la (𝓝 y)) :
    Tendsto (fun j ↦ la.limUnder (fun i ↦ f (i, j))) lb (𝓝 L) :=
  tendsto_of_tendsto_prod hf (hg.mono fun _ hj ↦ tendsto_nhds_limUnder hj)

/-- Let $X$ be a non-empty regular topological space and let $\mathcal{F}, \mathcal{G}$ be filters
on index sets $I, J$ with $\mathcal{G}$ non-trivial. If $f : I \times J \to X$ converges to $L$
along $\mathcal{F} \times \mathcal{G}$ and $j \mapsto f(i, j)$ converges along $\mathcal{G}$ for
$\mathcal{F}$-eventually all $i \in I$, then $i \mapsto \lim_{j \to \mathcal{G}} f(i, j)$ converges
to $L$ along $\mathcal{F}$. -/
theorem tendsto_limUnder_of_tendsto_prod_left [Nonempty α] {la : Filter ι} {lb : Filter κ}
    [lb.NeBot] {f : ι × κ → α} {L : α}
    (hf : Tendsto f (la ×ˢ lb) (𝓝 L))
    (hh : ∀ᶠ i in la, ∃ y, Tendsto (fun j ↦ f (i, j)) lb (𝓝 y)) :
    Tendsto (fun i ↦ lb.limUnder (fun j ↦ f (i, j))) la (𝓝 L) :=
  tendsto_of_tendsto_prod_left hf (hh.mono fun _ hi ↦ tendsto_nhds_limUnder hi)

/-- Let $I, J$ be preordered sets such that the upper-ray filter on $I$ is non-trivial, and let $X$
be a regular topological space. If $f : I \times J \to X$ converges to $L$ along
$\infty \times \infty$ and $\lim_{i \to \infty} f(i, j) = g(j)$ for eventually all $j \in J$, then
$\lim_{j \to \infty} g(j) = L$. -/
theorem tendsto_iterated_of_tendsto_prod_atTop [Preorder ι] [(atTop : Filter ι).NeBot]
    [Preorder κ] {f : ι × κ → α} {g : κ → α} {L : α}
    (hf : Tendsto f (atTop ×ˢ atTop) (𝓝 L))
    (hg : ∀ᶠ j in atTop, Tendsto (fun i ↦ f (i, j)) atTop (𝓝 (g j))) :
    Tendsto g atTop (𝓝 L) :=
  tendsto_of_tendsto_prod hf hg

/-- Let $I, J$ be preordered sets such that the upper-ray filter on $J$ is non-trivial, and let $X$
be a regular topological space. If $f : I \times J \to X$ converges to $L$ along
$\infty \times \infty$ and $\lim_{j \to \infty} f(i, j) = h(i)$ for eventually all $i \in I$, then
$\lim_{i \to \infty} h(i) = L$. -/
theorem tendsto_iterated_of_tendsto_prod_atTop_left [Preorder ι] [Preorder κ]
    [(atTop : Filter κ).NeBot] {f : ι × κ → α} {h : ι → α} {L : α}
    (hf : Tendsto f (atTop ×ˢ atTop) (𝓝 L))
    (hh : ∀ᶠ i in atTop, Tendsto (fun j ↦ f (i, j)) atTop (𝓝 (h i))) :
    Tendsto h atTop (𝓝 L) :=
  tendsto_of_tendsto_prod_left hf hh

end Filter

end RegularIteratedLimits

section HausdorffRegularIteratedLimits

namespace Filter

open Topology

variable {ι κ α : Type*} [TopologicalSpace α] [T2Space α] [RegularSpace α] [Nonempty α]

/-- Let $X$ be a non-empty Hausdorff regular topological space and let $\mathcal{F}, \mathcal{G}$
be non-trivial filters on $I, J$. If $f : I \times J \to X$ converges to $L$ along
$\mathcal{F} \times \mathcal{G}$ and $i \mapsto f(i, j)$ converges along $\mathcal{F}$ for
$\mathcal{G}$-eventually all $j \in J$, then
$\lim_{j \to \mathcal{G}} \lim_{i \to \mathcal{F}} f(i, j) = L$. -/
theorem limUnder_limUnder_of_tendsto_prod {la : Filter ι} {lb : Filter κ} [la.NeBot] [lb.NeBot]
    {f : ι × κ → α} {L : α}
    (hf : Tendsto f (la ×ˢ lb) (𝓝 L))
    (hg : ∀ᶠ j in lb, ∃ y, Tendsto (fun i ↦ f (i, j)) la (𝓝 y)) :
    lb.limUnder (fun j ↦ la.limUnder (fun i ↦ f (i, j))) = L :=
  (tendsto_limUnder_of_tendsto_prod hf hg).limUnder_eq

/-- Let $X$ be a non-empty Hausdorff regular topological space and let $\mathcal{F}, \mathcal{G}$
be non-trivial filters on $I, J$. If $f : I \times J \to X$ converges to $L$ along
$\mathcal{F} \times \mathcal{G}$ and $j \mapsto f(i, j)$ converges along $\mathcal{G}$ for
$\mathcal{F}$-eventually all $i \in I$, then
$\lim_{i \to \mathcal{F}} \lim_{j \to \mathcal{G}} f(i, j) = L$. -/
theorem limUnder_limUnder_of_tendsto_prod_left {la : Filter ι} {lb : Filter κ} [la.NeBot]
    [lb.NeBot] {f : ι × κ → α} {L : α}
    (hf : Tendsto f (la ×ˢ lb) (𝓝 L))
    (hh : ∀ᶠ i in la, ∃ y, Tendsto (fun j ↦ f (i, j)) lb (𝓝 y)) :
    la.limUnder (fun i ↦ lb.limUnder (fun j ↦ f (i, j))) = L :=
  (tendsto_limUnder_of_tendsto_prod_left hf hh).limUnder_eq

/-- Let $X$ be a non-empty Hausdorff regular topological space and let $\mathcal{F}, \mathcal{G}$
be non-trivial filters on $I, J$. If $f : I \times J \to X$ converges along
$\mathcal{F} \times \mathcal{G}$, $i \mapsto f(i, j)$ converges along $\mathcal{F}$ for
$\mathcal{G}$-eventually all $j \in J$, and $j \mapsto f(i, j)$ converges along $\mathcal{G}$ for
$\mathcal{F}$-eventually all $i \in I$, then
$\lim_{j \to \mathcal{G}} \lim_{i \to \mathcal{F}} f(i, j) =
\lim_{i \to \mathcal{F}} \lim_{j \to \mathcal{G}} f(i, j)$. -/
theorem limUnder_limUnder_comm_of_tendsto_prod {la : Filter ι} {lb : Filter κ} [la.NeBot]
    [lb.NeBot] {f : ι × κ → α} {L : α}
    (hf : Tendsto f (la ×ˢ lb) (𝓝 L))
    (hg : ∀ᶠ j in lb, ∃ y, Tendsto (fun i ↦ f (i, j)) la (𝓝 y))
    (hh : ∀ᶠ i in la, ∃ y, Tendsto (fun j ↦ f (i, j)) lb (𝓝 y)) :
    lb.limUnder (fun j ↦ la.limUnder (fun i ↦ f (i, j))) =
      la.limUnder (fun i ↦ lb.limUnder (fun j ↦ f (i, j))) :=
  (limUnder_limUnder_of_tendsto_prod hf hg).trans
    (limUnder_limUnder_of_tendsto_prod_left hf hh).symm

/-- Non-vacuity witness on the nontrivial Hausdorff regular space $\mathbb{R}$ over
$\mathbb{N} \times \mathbb{N}$ along $\mathrm{atTop} \times \mathrm{atTop}$: the non-constant map
$(i, j) \mapsto 1 + (i + 1)^{-1} + (j + 1)^{-1}$ satisfies joint convergence to $1$, distinct
nontrivial inner limits along each coordinate, and commuting iterated `Filter.limUnder` limits
evaluating to $1$. -/
theorem exists_tendsto_prod_atTop_limUnder_comm_real :
    ∃ f : ℕ × ℕ → ℝ, f (0, 0) ≠ 1 ∧
      Tendsto f (atTop ×ˢ atTop) (𝓝 1) ∧
      (∀ j : ℕ, Tendsto (fun i : ℕ ↦ f (i, j)) atTop (𝓝 (1 + ((j + 1 : ℕ) : ℝ)⁻¹))) ∧
      (∀ i : ℕ, Tendsto (fun j : ℕ ↦ f (i, j)) atTop (𝓝 (1 + ((i + 1 : ℕ) : ℝ)⁻¹))) ∧
      atTop.limUnder (fun j : ℕ ↦ atTop.limUnder (fun i : ℕ ↦ f (i, j))) = 1 ∧
      atTop.limUnder (fun j : ℕ ↦ atTop.limUnder (fun i : ℕ ↦ f (i, j))) =
        atTop.limUnder (fun i : ℕ ↦ atTop.limUnder (fun j : ℕ ↦ f (i, j))) := by
  let u : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
  have h_cast : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop :=
    tendsto_atTop.2 fun b ↦
      let ⟨n, hn⟩ := exists_nat_ge b
      eventually_atTop.2 ⟨n, fun _ hm ↦ hn.trans (Nat.cast_le.2 hm)⟩
  have hu : Tendsto u atTop (𝓝 0) :=
    (h_cast.comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop
  let f : ℕ × ℕ → ℝ := fun p ↦ 1 + u p.1 + u p.2
  have hf : Tendsto f (atTop ×ˢ atTop) (𝓝 1) := by
    have h1 : Tendsto f (atTop ×ˢ atTop) (𝓝 (1 + 0 + 0)) :=
      (tendsto_const_nhds.add (hu.comp tendsto_fst)).add (hu.comp tendsto_snd)
    simpa only [add_zero] using h1
  have hg : ∀ j : ℕ, Tendsto (fun i : ℕ ↦ f (i, j)) atTop (𝓝 (1 + u j)) := fun j ↦ by
    have h1 : Tendsto (fun i : ℕ ↦ 1 + u i + u j) atTop (𝓝 (1 + 0 + u j)) :=
      (tendsto_const_nhds.add hu).add tendsto_const_nhds
    simpa only [add_zero] using h1
  have hh : ∀ i : ℕ, Tendsto (fun j : ℕ ↦ f (i, j)) atTop (𝓝 (1 + u i)) := fun i ↦ by
    have h1 : Tendsto (fun j : ℕ ↦ 1 + u i + u j) atTop (𝓝 (1 + u i + 0)) :=
      tendsto_const_nhds.add hu
    simpa only [add_zero] using h1
  have hg_ex : ∀ᶠ j : ℕ in atTop, ∃ y, Tendsto (fun i : ℕ ↦ f (i, j)) atTop (𝓝 y) :=
    Eventually.of_forall fun j ↦ ⟨1 + u j, hg j⟩
  have hh_ex : ∀ᶠ i : ℕ in atTop, ∃ y, Tendsto (fun j : ℕ ↦ f (i, j)) atTop (𝓝 y) :=
    Eventually.of_forall fun i ↦ ⟨1 + u i, hh i⟩
  refine ⟨f, ?_, hf, hg, hh, limUnder_limUnder_of_tendsto_prod hf hg_ex,
    limUnder_limUnder_comm_of_tendsto_prod hf hg_ex hh_ex⟩
  dsimp only [f, u]
  norm_num

end Filter

end HausdorffRegularIteratedLimits
