module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.LowDimTopology.Heegaard.Nice
public import TauCeti.LowDimTopology.Heegaard.StrongAdmissibility

/-!
# Curve-Swap Dual `(Σ, β, α, z)` of Pointed Heegaard Diagrams

This module develops curve-swap duality (`swap`) for finite pointed Heegaard intersection and
region incidence systems (`TauCeti.HeegaardIntersectionSystem` and `TauCeti.HeegaardRegionSystem`).
Exchanging the oriented `α`- and `β`-curve progressions together with their left and right region
incidences yields a strict involution `H.swap.swap = H` and an explicit generator bijection
`TauCeti.HeegaardIntersectionSystem.swapGeneratorEquiv` preserving `generatorChain`. Domains in
`H.swap` reverse direction (`H.swap.IsDomainBetween x y D ↔
H.IsDomainBetween (H.swapGeneratorEquiv y) (H.swapGeneratorEquiv x) D`), while periodic domains,
weak admissibility, point measures, corner counts, Euler measures, combinatorial Maslov indices
(up to generator order), niceness, `WeaklyAdmissibleAt`, and `StronglyAdmissible` are preserved.

## Main declarations

- `TauCeti.HeegaardIntersectionSystem.swap`,
  `TauCeti.HeegaardIntersectionSystem.swapGeneratorEquiv`: curve-swap duality on finite Heegaard
  intersection systems and their generators.
- `TauCeti.HeegaardRegionSystem.swap`,
  `TauCeti.HeegaardRegionSystem.swapGeneratorEquiv`,
  `TauCeti.HeegaardRegionSystem.swapChainLinearEquiv`: curve-swap dual `(Σ, β, α, z)` on pointed
  Heegaard region systems and the induced generator chain linear equivalence.
- `TauCeti.HeegaardRegionSystem.isDomainBetween_swap_iff`,
  `TauCeti.HeegaardRegionSystem.periodicDomains_swap`,
  `TauCeti.HeegaardRegionSystem.weaklyAdmissible_swap_iff`,
  `TauCeti.HeegaardRegionSystem.pointMeasure_swap`,
  `TauCeti.HeegaardRegionSystem.generatorPointMeasure_swap`,
  `TauCeti.HeegaardRegionSystem.cornerCount_swap`,
  `TauCeti.HeegaardRegionSystem.isNice_swap_iff`,
  `TauCeti.HeegaardRegionSystem.eulerMeasure_swap`,
  `TauCeti.HeegaardRegionSystem.maslovIndex_swap`,
  `TauCeti.HeegaardRegionSystem.weaklyAdmissibleAt_swap_iff`,
  `TauCeti.HeegaardRegionSystem.stronglyAdmissible_swap_iff`: domain reversal, Maslov, niceness,
  and admissibility symmetries under curve-swap duality.
-/

public section

namespace TauCeti

namespace HeegaardIntersectionSystem

/-! ### Curve-swap (`swap`) on intersection systems -/

section Swap

variable {n : ℕ} {Point : Type*}

/-- The curve-swap dual of a finite Heegaard intersection system, exchanging the `α`- and
`β`-curve labels at every intersection point. -/
@[expose]
def swap (D : HeegaardIntersectionSystem n Point) : HeegaardIntersectionSystem n Point where
  pointFintype := D.pointFintype
  alpha := D.beta
  beta := D.alpha

/-- Defining formula for `TauCeti.HeegaardIntersectionSystem.swap`. -/
theorem swap_def (D : HeegaardIntersectionSystem n Point) :
    D.swap = { pointFintype := D.pointFintype, alpha := D.beta, beta := D.alpha } := rfl

/-- The `α`-curve label in `D.swap` is the `β`-curve label in `D`. -/
@[simp, grind =]
theorem swap_alpha (D : HeegaardIntersectionSystem n Point) (p : Point) :
    D.swap.alpha p = D.beta p := rfl

/-- The `β`-curve label in `D.swap` is the `α`-curve label in `D`. -/
@[simp, grind =]
theorem swap_beta (D : HeegaardIntersectionSystem n Point) (p : Point) :
    D.swap.beta p = D.alpha p := rfl

/-- Curve-swap duality on `HeegaardIntersectionSystem` is a strict involution. -/
@[simp]
theorem swap_swap (D : HeegaardIntersectionSystem n Point) : D.swap.swap = D := by ext p <;> rfl

/-- Explicit bijection from the generators of `D.swap` to the generators of `D`, inverting the
curve-index matching permutation and reindexing the chosen intersection points accordingly. -/
@[expose]
def swapGeneratorEquiv (D : HeegaardIntersectionSystem n Point) :
    D.swap.Generator ≃ D.Generator where
  toFun g := D.generatorOf g.1.symm (fun i ↦ D.swap.point g (g.1.symm i))
    (fun i ↦ by simpa using D.swap.beta_coe g (g.1.symm i))
    (fun i ↦ by simpa using D.swap.alpha_coe g (g.1.symm i))
  invFun g := D.swap.generatorOf g.1.symm (fun j ↦ D.point g (g.1.symm j))
    (fun _ ↦ by simp) (fun _ ↦ by simp)
  left_inv g := D.swap.point_injective <| funext fun j ↦ by
    simp only [point_apply, generatorOf_val, generatorOf_fst, Equiv.symm_symm]
    exact congrArg (fun k ↦ (g.2 k : Point)) (g.1.symm_apply_apply j)
  right_inv g := D.point_injective <| funext fun i ↦ by
    simp only [point_apply, generatorOf_val, generatorOf_fst, Equiv.symm_symm]
    exact congrArg (fun k ↦ (g.2 k : Point)) (g.1.symm_apply_apply i)

/-- Forward formula for `TauCeti.HeegaardIntersectionSystem.swapGeneratorEquiv`. -/
theorem swapGeneratorEquiv_apply (D : HeegaardIntersectionSystem n Point) (g : D.swap.Generator) :
    D.swapGeneratorEquiv g = D.generatorOf g.1.symm (fun i ↦ D.swap.point g (g.1.symm i))
      (fun i ↦ by simpa using D.swap.beta_coe g (g.1.symm i))
      (fun i ↦ by simpa using D.swap.alpha_coe g (g.1.symm i)) := rfl

/-- Inverse formula for `TauCeti.HeegaardIntersectionSystem.swapGeneratorEquiv`. -/
theorem swapGeneratorEquiv_symm_apply (D : HeegaardIntersectionSystem n Point) (g : D.Generator) :
    D.swapGeneratorEquiv.symm g = D.swap.generatorOf g.1.symm (fun j ↦ D.point g (g.1.symm j))
      (fun _ ↦ by simp) (fun _ ↦ by simp) := rfl

/-- Chosen intersection point of `D.swapGeneratorEquiv g` on curve `i`. -/
theorem point_swapGeneratorEquiv (D : HeegaardIntersectionSystem n Point)
    (g : D.swap.Generator) (i : Fin n) :
    D.point (D.swapGeneratorEquiv g) i = D.swap.point g (g.1.symm i) := by
  simp [swapGeneratorEquiv_apply]

/-- Underlying intersection point on curve `i` of `D.swapGeneratorEquiv g`. -/
@[simp]
theorem coe_snd_swapGeneratorEquiv (D : HeegaardIntersectionSystem n Point)
    (g : D.swap.Generator) (i : Fin n) :
    ((D.swapGeneratorEquiv g).2 i : Point) = g.2 (g.1.symm i) := by
  simpa only [point_apply] using D.point_swapGeneratorEquiv g i

/-- Chosen intersection point of `D.swapGeneratorEquiv.symm g` on curve `j`. -/
theorem point_swapGeneratorEquiv_symm (D : HeegaardIntersectionSystem n Point)
    (g : D.Generator) (j : Fin n) :
    D.swap.point (D.swapGeneratorEquiv.symm g) j = D.point g (g.1.symm j) := by
  simp [swapGeneratorEquiv_symm_apply]

/-- Underlying intersection point on curve `j` of `D.swapGeneratorEquiv.symm g`. -/
@[simp]
theorem coe_snd_swapGeneratorEquiv_symm (D : HeegaardIntersectionSystem n Point)
    (g : D.Generator) (j : Fin n) :
    ((D.swapGeneratorEquiv.symm g).2 j : Point) = g.2 (g.1.symm j) := by
  simpa only [point_apply] using D.point_swapGeneratorEquiv_symm g j

/-- `swapGeneratorEquiv` preserves the `0`-chain indicator of a generator's intersection points. -/
@[simp]
theorem generatorChain_swapGeneratorEquiv (D : HeegaardIntersectionSystem n Point)
    (x : D.swap.Generator) :
    D.generatorChain (D.swapGeneratorEquiv x) = D.swap.generatorChain x := by
  classical
  funext q
  rw [generatorChain_apply, generatorChain_apply, point_swapGeneratorEquiv, swap_alpha]
  simp only [point_apply]
  refine ite_congr (propext ⟨?_, ?_⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · intro h
    have h0 := D.swap.alpha_coe x (x.1.symm (D.alpha q))
    rw [swap_alpha, h] at h0
    rwa [h0]
  · intro h
    have h0 := D.swap.beta_coe x (D.beta q)
    rw [swap_beta, h] at h0
    rwa [h0, Equiv.symm_apply_apply]

/-- `swapGeneratorEquiv.symm` preserves the `0`-chain indicator of a generator's intersection
points. -/
@[simp]
theorem generatorChain_swapGeneratorEquiv_symm (D : HeegaardIntersectionSystem n Point)
    (x : D.Generator) :
    D.swap.generatorChain (D.swapGeneratorEquiv.symm x) = D.generatorChain x := by
  rw [← D.generatorChain_swapGeneratorEquiv (D.swapGeneratorEquiv.symm x), Equiv.apply_symm_apply]

end Swap

end HeegaardIntersectionSystem

namespace HeegaardRegionSystem

/-! ### Curve-swap dual `H.swap` (`(Σ, β, α, z)`) -/

section Swap

variable {n : ℕ} {Point Region Basepoint : Type*}
  (H : HeegaardRegionSystem n Point Region Basepoint)

/-- The curve-swap dual `(Σ, β, α, z)` of a pointed Heegaard region incidence system `H`,
exchanging the oriented `α`- and `β`-curve progressions together with their left and right region
incidences (`alphaLeft := H.betaLeft`, `alphaRight := H.betaRight`, `betaLeft := H.alphaLeft`,
`betaRight := H.alphaRight`). -/
@[expose]
def swap : HeegaardRegionSystem n Point Region Basepoint where
  toHeegaardIntersectionSystem := H.toHeegaardIntersectionSystem.swap
  alphaNext := H.betaNext
  alphaNext_isCycleOn := H.betaNext_isCycleOn
  betaNext := H.alphaNext
  betaNext_isCycleOn := H.alphaNext_isCycleOn
  alphaLeft := H.betaLeft
  alphaRight := H.betaRight
  betaLeft := H.alphaLeft
  betaRight := H.alphaRight
  regionNonempty := H.regionNonempty
  crossingCompatible p := by
    rcases H.crossingCompatible p with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
    · exact Or.inr ⟨h₂.symm, h₄.symm, h₁.symm, h₃.symm⟩
    · exact Or.inl ⟨h₃.symm, h₁.symm, h₄.symm, h₂.symm⟩
  regionCovered r := by
    rcases H.regionCovered r with ⟨p, hp | hp | hp | hp⟩ | hEmpty
    · exact Or.inl ⟨p, Or.inr (Or.inr (Or.inl hp))⟩
    · exact Or.inl ⟨p, Or.inr (Or.inr (Or.inr hp))⟩
    · exact Or.inl ⟨p, Or.inl hp⟩
    · exact Or.inl ⟨p, Or.inr (Or.inl hp)⟩
    · exact Or.inr hEmpty
  basepoint := H.basepoint

/-- Underlying intersection system of `H.swap`. -/
theorem swap_toHeegaardIntersectionSystem :
    H.swap.toHeegaardIntersectionSystem = H.toHeegaardIntersectionSystem.swap := rfl

/-- The `α`-curve label in `H.swap` is the `β`-curve label in `H`. -/
@[simp, grind =] theorem swap_alpha (p : Point) : H.swap.alpha p = H.beta p := rfl

/-- The `β`-curve label in `H.swap` is the `α`-curve label in `H`. -/
@[simp, grind =] theorem swap_beta (p : Point) : H.swap.beta p = H.alpha p := rfl

/-- The `α`-arc successor permutation of `H.swap` is `H.betaNext`. -/
@[simp, grind =] theorem swap_alphaNext : H.swap.alphaNext = H.betaNext := rfl

/-- The `β`-arc successor permutation of `H.swap` is `H.alphaNext`. -/
@[simp, grind =] theorem swap_betaNext : H.swap.betaNext = H.alphaNext := rfl

/-- The left `α`-side map of `H.swap` is `H.betaLeft`. -/
@[simp, grind =] theorem swap_alphaLeft : H.swap.alphaLeft = H.betaLeft := rfl

/-- The right `α`-side map of `H.swap` is `H.betaRight`. -/
@[simp, grind =] theorem swap_alphaRight : H.swap.alphaRight = H.betaRight := rfl

/-- The left `β`-side map of `H.swap` is `H.alphaLeft`. -/
@[simp, grind =] theorem swap_betaLeft : H.swap.betaLeft = H.alphaLeft := rfl

/-- The right `β`-side map of `H.swap` is `H.alphaRight`. -/
@[simp, grind =] theorem swap_betaRight : H.swap.betaRight = H.alphaRight := rfl

/-- Curve-swap duality leaves the basepoint map unchanged. -/
@[simp, grind =] theorem swap_basepoint : H.swap.basepoint = H.basepoint := rfl

/-- Curve-swap duality `H.swap` is a strict involution on `HeegaardRegionSystem`. -/
@[simp] theorem swap_swap : H.swap.swap = H := by ext <;> rfl

/-- Explicit bijection from the generators of `H.swap` to the generators of `H`. -/
abbrev swapGeneratorEquiv : H.swap.Generator ≃ H.Generator :=
  H.toHeegaardIntersectionSystem.swapGeneratorEquiv

/-- Linear chain isomorphism from `H.swap` chains to `H` chains induced by
`H.swapGeneratorEquiv`. -/
@[expose]
noncomputable def swapChainLinearEquiv :
    (H.swap.Generator →₀ ZMod 2) ≃ₗ[ZMod 2] (H.Generator →₀ ZMod 2) :=
  Finsupp.domLCongr H.swapGeneratorEquiv

/-- Action of `swapChainLinearEquiv` on a basis singleton `Finsupp.single x a`. -/
@[simp]
theorem swapChainLinearEquiv_single (x : H.swap.Generator) (a : ZMod 2) :
    H.swapChainLinearEquiv (Finsupp.single x a) = Finsupp.single (H.swapGeneratorEquiv x) a :=
  Finsupp.domLCongr_single _ x a

/-- Action of `swapChainLinearEquiv.symm` on a basis singleton `Finsupp.single x a`. -/
@[simp]
theorem swapChainLinearEquiv_symm_single (x : H.Generator) (a : ZMod 2) :
    H.swapChainLinearEquiv.symm (Finsupp.single x a) =
      Finsupp.single (H.swapGeneratorEquiv.symm x) a := by
  rw [swapChainLinearEquiv, Finsupp.domLCongr_symm, Finsupp.domLCongr_single]

/-- Coordinate evaluation of `H.swapChainLinearEquiv c` at a generator `x`. -/
@[simp]
theorem swapChainLinearEquiv_apply_apply (c : H.swap.Generator →₀ ZMod 2) (x : H.Generator) :
    H.swapChainLinearEquiv c x = c (H.swapGeneratorEquiv.symm x) := rfl

/-- Coordinate evaluation of `H.swapChainLinearEquiv.symm c` at a swapped generator `x`. -/
@[simp]
theorem swapChainLinearEquiv_symm_apply_apply (c : H.Generator →₀ ZMod 2) (x : H.swap.Generator) :
    H.swapChainLinearEquiv.symm c x = c (H.swapGeneratorEquiv x) := rfl

/-- The `α`-boundary of a domain in `H.swap` is its `β`-boundary in `H`. -/
@[simp]
theorem swap_alphaBoundary : H.swap.alphaBoundary = H.betaBoundary := by
  ext D p; simp [alphaBoundary_apply, betaBoundary_apply]

/-- The `β`-boundary of a domain in `H.swap` is its `α`-boundary in `H`. -/
@[simp]
theorem swap_betaBoundary : H.swap.betaBoundary = H.alphaBoundary := by
  ext D p; simp [alphaBoundary_apply, betaBoundary_apply]

/-- The `α`-arc boundary operator of `H.swap` is the `β`-arc boundary operator of `H`. -/
@[simp]
theorem swap_alphaArcBoundary : H.swap.alphaArcBoundary = H.betaArcBoundary := by
  ext c p; simp [alphaArcBoundary_apply, betaArcBoundary_apply]

/-- The `β`-arc boundary operator of `H.swap` is the `α`-arc boundary operator of `H`. -/
@[simp]
theorem swap_betaArcBoundary : H.swap.betaArcBoundary = H.alphaArcBoundary := by
  ext c p; simp [alphaArcBoundary_apply, betaArcBoundary_apply]

/-- **Direction reversal of domains under curve-swap duality**: a domain `D` connects `x` to `y`
in `H.swap` if and only if `D` connects `H.swapGeneratorEquiv y` to `H.swapGeneratorEquiv x` in
`H`. -/
theorem isDomainBetween_swap_iff {x y : H.swap.Generator} {D : Region → ℤ} :
    H.swap.IsDomainBetween x y D ↔
      H.IsDomainBetween (H.swapGeneratorEquiv y) (H.swapGeneratorEquiv x) D := by
  rw [isDomainBetween_iff, isDomainBetween_iff, swap_alphaArcBoundary, swap_alphaBoundary,
    swap_betaArcBoundary, swap_betaBoundary]
  have hx : H.swap.generatorChain x = H.generatorChain (H.swapGeneratorEquiv x) :=
    (H.toHeegaardIntersectionSystem.generatorChain_swapGeneratorEquiv x).symm
  have hy : H.swap.generatorChain y = H.generatorChain (H.swapGeneratorEquiv y) :=
    (H.toHeegaardIntersectionSystem.generatorChain_swapGeneratorEquiv y).symm
  rw [hx, hy]
  exact and_comm

/-- Periodic domains are strictly invariant under curve-swap duality. -/
@[simp]
theorem periodicDomains_swap : H.swap.periodicDomains = H.periodicDomains := by
  ext P
  simp only [mem_periodicDomains_iff, swap_basepoint, swap_alphaArcBoundary, swap_alphaBoundary,
    swap_betaArcBoundary, swap_betaBoundary]
  tauto

/-- Weak admissibility is invariant under curve-swap duality. -/
@[simp]
theorem weaklyAdmissible_swap_iff : H.swap.WeaklyAdmissible ↔ H.WeaklyAdmissible := by
  simp [weaklyAdmissible_iff]

/-- Point measures of domains are invariant under curve-swap duality. -/
@[simp]
theorem pointMeasure_swap : H.swap.pointMeasure = H.pointMeasure := by
  ext D p; rw [pointMeasure_apply, H.pointMeasure_apply_beta]; rfl

/-- Generator point measures are preserved under `swapGeneratorEquiv`. -/
@[simp]
theorem generatorPointMeasure_swap (x : H.swap.Generator) :
    H.swap.generatorPointMeasure x = H.generatorPointMeasure (H.swapGeneratorEquiv x) := by
  ext D
  let _ : Fintype Point := H.pointFintype
  rw [generatorPointMeasure_eq_sum_generatorChain, generatorPointMeasure_eq_sum_generatorChain,
    pointMeasure_swap]
  have hx : H.swap.generatorChain x = H.generatorChain (H.swapGeneratorEquiv x) :=
    (H.toHeegaardIntersectionSystem.generatorChain_swapGeneratorEquiv x).symm
  rw [hx]

/-- Corner counts of complementary regions are invariant under curve-swap duality: around each
crossing `p`, the multiset of four corner regions read along `β` equals the multiset read along
`α`. -/
@[simp]
theorem cornerCount_swap [Fintype Point] [DecidableEq Region] (r : Region) :
    H.swap.cornerCount r = H.cornerCount r := by
  rw [cornerCount_eq_card, cornerCount_eq_card]
  let σ : Point → Equiv.Perm (Fin 4) := fun p ↦
    if H.alphaLeft (H.alphaNext.symm p) = H.betaLeft p ∧
        H.alphaRight (H.alphaNext.symm p) = H.betaLeft (H.betaNext.symm p) ∧
        H.alphaLeft p = H.betaRight p ∧
        H.alphaRight p = H.betaRight (H.betaNext.symm p) then
      Equiv.swap 0 2 * Equiv.swap 0 3 * Equiv.swap 0 1
    else
      Equiv.swap 0 1 * Equiv.swap 0 3 * Equiv.swap 0 2
  let e : Point × Fin 4 ≃ Point × Fin 4 :=
    { toFun := fun c ↦ (c.1, σ c.1 c.2)
      invFun := fun c ↦ (c.1, (σ c.1).symm c.2)
      left_inv := fun c ↦ Prod.ext rfl ((σ c.1).symm_apply_apply c.2)
      right_inv := fun c ↦ Prod.ext rfl ((σ c.1).apply_symm_apply c.2) }
  refine Finset.card_equiv e fun ⟨p, i⟩ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change H.swap.cornerRegion p i = r ↔ H.cornerRegion p (σ p i) = r
  dsimp only [σ]
  split_ifs with h
  · rcases h with ⟨h₁, h₂, h₃, h₄⟩
    fin_cases i <;> simp [cornerRegion_eq, Equiv.swap_apply_def, h₁, h₂, h₃, h₄]
  · rcases (H.crossingCompatible p).resolve_left h with ⟨h₁, h₂, h₃, h₄⟩
    fin_cases i <;> simp [cornerRegion_eq, Equiv.swap_apply_def, h₁, h₂, h₃, h₄]

/-- Niceness is invariant under curve-swap duality. -/
@[simp]
theorem isNice_swap_iff [Fintype Point] [DecidableEq Region] {χ : Region → ℤ} :
    H.swap.IsNice χ ↔ H.IsNice χ := by simp [isNice_iff]

/-- Euler measures of domains are invariant under curve-swap duality. -/
@[simp]
theorem eulerMeasure_swap [Fintype Point] [DecidableEq Region] [Fintype Region]
    (χ : Region → ℤ) : H.swap.eulerMeasure χ = H.eulerMeasure χ := by
  ext D; simp [eulerMeasure_apply]

/-- **Maslov index symmetry under curve-swap duality**: the combinatorial Maslov index of `D` from
`x` to `y` in `H.swap` equals the Maslov index of `D` from `H.swapGeneratorEquiv y` to
`H.swapGeneratorEquiv x` in `H`. -/
theorem maslovIndex_swap [Fintype Point] [DecidableEq Region] [Fintype Region]
    (χ : Region → ℤ) (x y : H.swap.Generator) (D : Region → ℤ) :
    H.swap.maslovIndex χ x y D =
      H.maslovIndex χ (H.swapGeneratorEquiv y) (H.swapGeneratorEquiv x) D := by
  simp only [maslovIndex_apply, eulerMeasure_swap, generatorPointMeasure_swap]; ring

/-- Spin^c-refined weak admissibility at a generator is preserved under `swapGeneratorEquiv`. -/
@[simp]
theorem weaklyAdmissibleAt_swap_iff [Fintype Point] [DecidableEq Region] [Fintype Region]
    {χ : Region → ℤ} {x : H.swap.Generator} :
    H.swap.WeaklyAdmissibleAt χ x ↔ H.WeaklyAdmissibleAt χ (H.swapGeneratorEquiv x) := by
  simp [weaklyAdmissibleAt_iff]

/-- Strong admissibility at a generator is preserved under `swapGeneratorEquiv`. -/
@[simp]
theorem stronglyAdmissible_swap_iff [Fintype Point] [DecidableEq Region] [Fintype Region]
    {χ : Region → ℤ} {x : H.swap.Generator} :
    H.swap.StronglyAdmissible χ x ↔ H.StronglyAdmissible χ (H.swapGeneratorEquiv x) := by
  simp [stronglyAdmissible_iff]

end Swap

end HeegaardRegionSystem

end TauCeti

end
