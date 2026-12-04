module

public import PaperLib.RingTheory.CyclicCohomology.HochschildHomology
public import Mathlib.RingTheory.GradedAlgebra.Basic

import Mathlib.Algebra.Module.BigOperators
import TauCeti.Data.Fin.Basic

/-!
# Weight-Graded Hochschild and Cyclic Complexes and Rinehart's Contraction

For a nonnegatively graded associative algebra `R = ⨁_{d ≥ 0} 𝒜 d` over a commutative ring `k`,
the Hochschild chain module `C_n(R) = R^{⊗ (n + 1)}` contains the weight-`w` submodule `C_n(R)_w`
spanned by pure tensors `a_0 ⊗ ⋯ ⊗ a_n` whose homogeneous degrees sum to `w`. All standard chain
operators — Hochschild faces, Hochschild boundary `b_n`, bar boundary `b'_n`, signed cyclic
operator `t_n`, cyclic norm `N_n`, bar contraction `s_n`, Connes' operator `B_n`, and unnormalized
cyclic row homotopy `H̃_n` — preserve `C_n(R)_w`.

Restricting the Hochschild and cyclic complexes to weight `w` produces the weight-`w` Hochschild
homology `HH_n(R)_w` and weight-`w` cyclic homology `HC_n(R)_w`, connected by the canonical
comparison map `I_{n,w} : HH_n(R)_w → HC_n(R)_w` and Connes' operator
`B_{n,w} : HC_n(R)_w → HH_{n+1}(R)_w`.

Section 2 defines the Euler derivation `D(x) = d • x` (`x ∈ 𝒜 d`) and Rinehart's contraction
`α_n : C_{n+1}(R) → C_n(R)` (`a_0 ⊗ a_1 ⊗ ⋯ ⊗ a_{n+1} ↦ (a_0 · D(a_1)) ⊗ a_2 ⊗ ⋯ ⊗ a_{n+1}`),
and proves the two fundamental chain identities:
* `α_n ∘ b_{n+1} + b_n ∘ α_{n+1} = 0`,
* `α_n(B_n x) - w • x ∈ im((1 - t_n)|_{C_n(R)_w})` for every `x ∈ C_n(R)_w`.

## Main declarations

* `TauCeti.hochschildWeightSubmodule`, `TauCeti.linearMap_mem_hochschildWeightSubmodule`:
  weight-`w` Hochschild chains `C_n(R)_w` and its linear-map invariance criterion.
* `TauCeti.hochschildWeightBoundary`, `TauCeti.hochschildWeightCycles`,
  `TauCeti.hochschildWeightBoundaries`, `TauCeti.hochschildWeightHomology`: weight-`w` Hochschild
  complex and homology `HH_n(R)_w`.
* `TauCeti.cyclicWeightRelSubmodule`, `TauCeti.cyclicWeightChains`,
  `TauCeti.cyclicWeightBoundary`, `TauCeti.cyclicWeightCycles`, `TauCeti.cyclicWeightBoundaries`,
  `TauCeti.cyclicWeightHomology`: weight-`w` cyclic complex and homology `HC_n(R)_w`.
* `TauCeti.hochschildWeightHomology.toCyclic`, `TauCeti.cyclicWeightHomology.connesB`:
  weight-`w` comparison maps.
* `TauCeti.derivationContract`, `TauCeti.derivationContract_comp_hochschildBoundary_add`,
  `TauCeti.eulerDeriv`, `TauCeti.rinehartAlpha`,
  `TauCeti.rinehartAlpha_comp_hochschildBoundary_add`,
  `TauCeti.rinehartAlpha_connesChainB_sub_smul_mem`: Euler derivation and Rinehart homotopy.
-/

public section

noncomputable section

open PiTensorProduct DirectSum

namespace TauCeti

/-! ### Section 1: Weight-`w` subcomplex and weight-`w` Hochschild and cyclic homology -/

section WeightSubmodule

variable (k R : Type*) [CommRing k] [Ring R] [Algebra k R] (𝒜 : ℕ → Submodule k R)

/-- The weight-`w` submodule `C_n(R)_w ≤ C_n(R)`, spanned by pure tensors `a_0 ⊗ ⋯ ⊗ a_n` whose
homogeneous degrees sum to `w`. -/
def hochschildWeightSubmodule (n w : ℕ) : Submodule k (hochschildChains k R n) :=
  Submodule.span k
    {x : hochschildChains k R n |
      ∃ (r : Fin (n + 1) → R) (d : Fin (n + 1) → ℕ),
        (∀ i, r i ∈ 𝒜 (d i)) ∧ (∑ i, d i = w) ∧ x = tprod k r}

/-- Defining span formula for `hochschildWeightSubmodule`. -/
theorem hochschildWeightSubmodule_def (n w : ℕ) :
    hochschildWeightSubmodule k R 𝒜 n w = Submodule.span k
      {x : hochschildChains k R n | ∃ (r : Fin (n + 1) → R) (d : Fin (n + 1) → ℕ),
        (∀ i, r i ∈ 𝒜 (d i)) ∧ (∑ i, d i = w) ∧ x = tprod k r} := (rfl)

/-- A pure tensor of homogeneous elements whose degrees sum to `w` lies in
`hochschildWeightSubmodule k R 𝒜 n w`. -/
theorem tprod_mem_hochschildWeightSubmodule {n w : ℕ} {r : Fin (n + 1) → R} {d : Fin (n + 1) → ℕ}
    (hr : ∀ i, r i ∈ 𝒜 (d i)) (hd : ∑ i, d i = w) :
    tprod k r ∈ hochschildWeightSubmodule k R 𝒜 n w :=
  Submodule.subset_span ⟨r, d, hr, hd, rfl⟩

/-- A `k`-linear map between Hochschild chain modules preserves total weight `w` once it maps every
homogeneous pure tensor of total weight `w` into `hochschildWeightSubmodule k R 𝒜 n w`. -/
theorem linearMap_mem_hochschildWeightSubmodule {m n w : ℕ}
    (f : hochschildChains k R m →ₗ[k] hochschildChains k R n)
    (hf : ∀ (r : Fin (m + 1) → R) (d : Fin (m + 1) → ℕ),
      (∀ i, r i ∈ 𝒜 (d i)) → (∑ i, d i = w) →
      f (tprod k r) ∈ hochschildWeightSubmodule k R 𝒜 n w)
    {x : hochschildChains k R m} (hx : x ∈ hochschildWeightSubmodule k R 𝒜 m w) :
    f x ∈ hochschildWeightSubmodule k R 𝒜 n w := by
  refine Submodule.span_induction (p := fun y _ ↦ f y ∈ hochschildWeightSubmodule k R 𝒜 n w)
    (fun _ hx ↦ by obtain ⟨r, d, hr, hd, rfl⟩ := hx; exact hf r d hr hd)
    (by rw [map_zero]; exact zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx

/-- The cyclic chain operator preserves total weight `w`. -/
theorem cyclicChainOperator_mem_hochschildWeightSubmodule {n w : ℕ}
    {x : hochschildChains k R n} (hx : x ∈ hochschildWeightSubmodule k R 𝒜 n w) :
    cyclicChainOperator k R n x ∈ hochschildWeightSubmodule k R 𝒜 n w := by
  refine linearMap_mem_hochschildWeightSubmodule k R 𝒜 (cyclicChainOperator k R n)
    (fun r d hr hd ↦ ?_) hx
  rw [cyclicChainOperator_tprod]
  refine Submodule.smul_mem _ _ (tprod_mem_hochschildWeightSubmodule k R 𝒜
    (d := fun i ↦ d ((finRotate (n + 1)).symm i)) (fun i ↦ hr _) ?_)
  rw [Equiv.sum_comp (finRotate (n + 1)).symm d, hd]

/-- Every power of the cyclic chain operator preserves total weight `w`. -/
theorem cyclicChainOperator_pow_mem_hochschildWeightSubmodule {n w : ℕ} (m : ℕ)
    {x : hochschildChains k R n} (hx : x ∈ hochschildWeightSubmodule k R 𝒜 n w) :
    (cyclicChainOperator k R n ^ m) x ∈ hochschildWeightSubmodule k R 𝒜 n w := by
  induction m with
  | zero => simpa [pow_zero] using hx
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact cyclicChainOperator_mem_hochschildWeightSubmodule k R 𝒜 ih

/-- The cyclic norm operator preserves total weight `w`. -/
theorem cyclicChainNorm_mem_hochschildWeightSubmodule {n w : ℕ}
    {x : hochschildChains k R n} (hx : x ∈ hochschildWeightSubmodule k R 𝒜 n w) :
    cyclicChainNorm k R n x ∈ hochschildWeightSubmodule k R 𝒜 n w := by
  rw [cyclicChainNorm_def, LinearMap.coe_sum, Finset.sum_apply]
  exact sum_mem fun j _ ↦ cyclicChainOperator_pow_mem_hochschildWeightSubmodule k R 𝒜 j hx

/-- The unnormalized cyclic row homotopy preserves total weight `w`. -/
theorem unnormalizedCyclicChainRowHomotopy_mem_hochschildWeightSubmodule {n w : ℕ}
    {x : hochschildChains k R n} (hx : x ∈ hochschildWeightSubmodule k R 𝒜 n w) :
    unnormalizedCyclicChainRowHomotopy k R n x ∈ hochschildWeightSubmodule k R 𝒜 n w := by
  rw [unnormalizedCyclicChainRowHomotopy_def, LinearMap.coe_sum, Finset.sum_apply]
  refine sum_mem fun j _ ↦ ?_
  rw [LinearMap.coe_sum, Finset.sum_apply]
  exact sum_mem fun m _ ↦ cyclicChainOperator_pow_mem_hochschildWeightSubmodule k R 𝒜 m hx

/-- Weight-`w` cyclic relation submodule `im((1 - t_n)|_{C_n(R)_w}) ≤ C_n(R)_w`. -/
def cyclicWeightRelSubmodule (n w : ℕ) : Submodule k (hochschildWeightSubmodule k R 𝒜 n w) :=
  LinearMap.range <| (1 - cyclicChainOperator k R n).restrict fun _ hx ↦
    sub_mem hx (cyclicChainOperator_mem_hochschildWeightSubmodule k R 𝒜 hx)

/-- Membership criterion for `cyclicWeightRelSubmodule`. -/
theorem mem_cyclicWeightRelSubmodule_iff {n w : ℕ} {x : hochschildWeightSubmodule k R 𝒜 n w} :
    x ∈ cyclicWeightRelSubmodule k R 𝒜 n w ↔
      ∃ u : hochschildWeightSubmodule k R 𝒜 n w, (1 - cyclicChainOperator k R n) u.1 = x.1 :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨u, congrArg Subtype.val hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩⟩

/-- In degree `0`, `cyclicWeightRelSubmodule k R 𝒜 0 w = ⊥`. -/
@[simp]
theorem cyclicWeightRelSubmodule_zero (w : ℕ) : cyclicWeightRelSubmodule k R 𝒜 0 w = ⊥ := by
  ext x
  simp only [mem_cyclicWeightRelSubmodule_iff, cyclicChainOperator_zero, sub_self,
    LinearMap.zero_apply, Submodule.mem_bot]
  exact ⟨fun ⟨_, h⟩ ↦ Subtype.ext h.symm, fun h ↦ ⟨0, by simp [h]⟩⟩

/-- Weight-`w` cyclic `n`-chains `C^λ_n(R)_w = C_n(R)_w / im(1 - t_n)`. -/
abbrev cyclicWeightChains (n w : ℕ) :=
  hochschildWeightSubmodule k R 𝒜 n w ⧸ cyclicWeightRelSubmodule k R 𝒜 n w

private theorem sum_fin_contractNth_add : ∀ {n : ℕ} (j : Fin (n + 1)) (d : Fin (n + 2) → ℕ),
    ∑ m : Fin (n + 1), Fin.contractNth j.castSucc (· + ·) d m = ∑ m : Fin (n + 2), d m
  | 0, j, d => by fin_cases j; simp [Fin.sum_univ_two, Fin.contractNth]
  | n + 1, j, d => by
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := d),
        Fin.sum_univ_succ (f := fun i : Fin (n + 2) ↦ d i.succ)]
      simp [Fin.contractNth, add_assoc]
    · rw [Fin.sum_univ_succ]
      have hs : ∀ m : Fin (n + 1), Fin.contractNth j'.succ.castSucc (· + ·) d m.succ =
          Fin.contractNth j'.castSucc (· + ·) (d ∘ Fin.succ) m := fun m ↦ by
        simp [Fin.contractNth, Function.comp_apply]
      simp_rw [show Fin.contractNth j'.succ.castSucc (· + ·) d 0 = d 0 by simp [Fin.contractNth],
        hs, sum_fin_contractNth_add j' (d ∘ Fin.succ)]
      exact (Fin.sum_univ_succ d).symm

variable [GradedAlgebra 𝒜]

/-- Every Hochschild face map preserves total weight `w`. -/
theorem hochschildChainFace_mem_hochschildWeightSubmodule {n w : ℕ} (i : Fin (n + 2))
    {x : hochschildChains k R (n + 1)} (hx : x ∈ hochschildWeightSubmodule k R 𝒜 (n + 1) w) :
    hochschildChainFace k R n i x ∈ hochschildWeightSubmodule k R 𝒜 n w := by
  refine linearMap_mem_hochschildWeightSubmodule k R 𝒜 (hochschildChainFace k R n i)
    (fun r d hr hd ↦ ?_) hx
  rw [hochschildChainFace_tprod]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [hochschildFace_last]
    refine tprod_mem_hochschildWeightSubmodule k R 𝒜
      (d := Fin.cons (d (Fin.last (n + 1)) + d 0) fun m : Fin n ↦ d m.castSucc.succ)
      (Fin.cases (by simpa using SetLike.mul_mem_graded (hr (Fin.last (n + 1))) (hr 0))
        (fun m' ↦ by simpa using hr m'.castSucc.succ)) <| by
      rw [Fin.sum_univ_succ]
      have htot : ∑ m : Fin (n + 2), d m =
          (d 0 + ∑ m : Fin n, d m.castSucc.succ) + d (Fin.last (n + 1)) := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]; rfl
      rw [htot] at hd; simp only [Fin.cons_zero, Fin.cons_succ]; omega
  · rw [hochschildFace_castSucc]
    refine tprod_mem_hochschildWeightSubmodule k R 𝒜 (d := Fin.contractNth j.castSucc (· + ·) d)
      (fun m ↦ ?_) (by rw [sum_fin_contractNth_add, hd])
    by_cases hlt : m.1 < j.1
    · simpa [Fin.contractNth, hlt] using hr m.castSucc
    · by_cases heq : m.1 = j.1
      · simpa [Fin.contractNth, hlt, heq] using SetLike.mul_mem_graded (hr m.castSucc) (hr m.succ)
      · simpa [Fin.contractNth, hlt, heq] using hr m.succ

/-- The Hochschild boundary preserves total weight `w`. -/
theorem hochschildBoundary_mem_hochschildWeightSubmodule {n w : ℕ}
    {x : hochschildChains k R (n + 1)} (hx : x ∈ hochschildWeightSubmodule k R 𝒜 (n + 1) w) :
    hochschildBoundary k R n x ∈ hochschildWeightSubmodule k R 𝒜 n w := by
  refine linearMap_mem_hochschildWeightSubmodule k R 𝒜 (hochschildBoundary k R n)
    (fun r d hr hd ↦ ?_) hx
  rw [hochschildBoundary_tprod]
  refine sum_mem fun i _ ↦ Submodule.smul_mem _ _ ?_
  rw [← hochschildChainFace_tprod]
  exact hochschildChainFace_mem_hochschildWeightSubmodule k R 𝒜 i
    (tprod_mem_hochschildWeightSubmodule k R 𝒜 hr hd)

/-- The bar boundary preserves total weight `w`. -/
theorem barBoundary_mem_hochschildWeightSubmodule {n w : ℕ}
    {x : hochschildChains k R (n + 1)} (hx : x ∈ hochschildWeightSubmodule k R 𝒜 (n + 1) w) :
    barBoundary k R n x ∈ hochschildWeightSubmodule k R 𝒜 n w := by
  refine linearMap_mem_hochschildWeightSubmodule k R 𝒜 (barBoundary k R n)
    (fun r d hr hd ↦ ?_) hx
  rw [barBoundary_tprod]
  refine sum_mem fun i _ ↦ Submodule.smul_mem _ _ ?_
  rw [← hochschildChainFace_tprod]
  exact hochschildChainFace_mem_hochschildWeightSubmodule k R 𝒜 i.castSucc
    (tprod_mem_hochschildWeightSubmodule k R 𝒜 hr hd)

/-- The bar contracting homotopy `s_n` preserves total weight `w`. -/
theorem barChainContraction_mem_hochschildWeightSubmodule {n w : ℕ}
    {x : hochschildChains k R n} (hx : x ∈ hochschildWeightSubmodule k R 𝒜 n w) :
    barChainContraction k R n x ∈ hochschildWeightSubmodule k R 𝒜 (n + 1) w := by
  refine linearMap_mem_hochschildWeightSubmodule k R 𝒜 (barChainContraction k R n)
    (fun r d hr hd ↦ ?_) hx
  rw [barChainContraction_tprod]
  refine tprod_mem_hochschildWeightSubmodule k R 𝒜 (d := Fin.cons 0 d)
    (Fin.cases (by simpa using SetLike.one_mem_graded 𝒜) (fun j ↦ by simpa using hr j))
    (by rw [Fin.sum_univ_succ]; simp [hd])

/-- Connes' chain operator `B_n` preserves total weight `w`. -/
theorem connesChainB_mem_hochschildWeightSubmodule {n w : ℕ}
    {x : hochschildChains k R n} (hx : x ∈ hochschildWeightSubmodule k R 𝒜 n w) :
    connesChainB k R n x ∈ hochschildWeightSubmodule k R 𝒜 (n + 1) w := by
  rw [connesChainB_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    one_apply_eq_self]
  have hs := barChainContraction_mem_hochschildWeightSubmodule k R 𝒜
    (cyclicChainNorm_mem_hochschildWeightSubmodule k R 𝒜 hx)
  exact sub_mem hs (cyclicChainOperator_mem_hochschildWeightSubmodule k R 𝒜 hs)

/-- Restricted Hochschild boundary `b_{n,w} : C_{n+1}(R)_w → C_n(R)_w`. -/
def hochschildWeightBoundary (n w : ℕ) :
    hochschildWeightSubmodule k R 𝒜 (n + 1) w →ₗ[k] hochschildWeightSubmodule k R 𝒜 n w :=
  (hochschildBoundary k R n).restrict fun _ hx ↦
    hochschildBoundary_mem_hochschildWeightSubmodule k R 𝒜 hx

/-- Underlying chain value of `hochschildWeightBoundary`. -/
@[simp]
theorem hochschildWeightBoundary_apply (n w : ℕ) (x : hochschildWeightSubmodule k R 𝒜 (n + 1) w) :
    (hochschildWeightBoundary k R 𝒜 n w x : hochschildChains k R n) =
      hochschildBoundary k R n x.1 := (rfl)

/-- `b_{n,w} ∘ b_{n+1,w} = 0` on weight-`w` chains. -/
theorem hochschildWeightBoundary_comp_hochschildWeightBoundary (n w : ℕ) :
    hochschildWeightBoundary k R 𝒜 n w ∘ₗ hochschildWeightBoundary k R 𝒜 (n + 1) w = 0 := by
  ext x
  exact LinearMap.congr_fun (hochschildBoundary_comp_hochschildBoundary k R n) x.1

/-- Weight-`w` Hochschild `n`-cycles `Z_n(R)_w ≤ C_n(R)_w`. -/
def hochschildWeightCycles :
    ∀ n : ℕ, (w : ℕ) → Submodule k (hochschildWeightSubmodule k R 𝒜 n w)
  | 0, _ => ⊤
  | n + 1, w => LinearMap.ker (hochschildWeightBoundary k R 𝒜 n w)

/-- Every weight-`w` `0`-chain is a cycle. -/
theorem hochschildWeightCycles_zero (w : ℕ) : hochschildWeightCycles k R 𝒜 0 w = ⊤ := (rfl)

/-- Weight-`w` `(n + 1)`-cycles are the kernel of `b_{n,w}`. -/
theorem hochschildWeightCycles_succ (n w : ℕ) :
    hochschildWeightCycles k R 𝒜 (n + 1) w = LinearMap.ker (hochschildWeightBoundary k R 𝒜 n w) :=
  (rfl)

/-- Boundaries lie in weight-`w` Hochschild cycles. -/
theorem hochschildWeightBoundary_mem_cycles (n w : ℕ)
    (x : hochschildWeightSubmodule k R 𝒜 (n + 1) w) :
    hochschildWeightBoundary k R 𝒜 n w x ∈ hochschildWeightCycles k R 𝒜 n w := by
  cases n with
  | zero => trivial
  | succ m =>
    rw [hochschildWeightCycles_succ, LinearMap.mem_ker]
    exact LinearMap.congr_fun
      (hochschildWeightBoundary_comp_hochschildWeightBoundary k R 𝒜 m w) x

/-- Weight-`w` Hochschild `n`-boundaries `B_n(R)_w ≤ Z_n(R)_w`. -/
def hochschildWeightBoundaries (n w : ℕ) : Submodule k (hochschildWeightCycles k R 𝒜 n w) :=
  LinearMap.range <| (hochschildWeightBoundary k R 𝒜 n w).codRestrict
    (hochschildWeightCycles k R 𝒜 n w) (hochschildWeightBoundary_mem_cycles k R 𝒜 n w)

/-- Membership in `hochschildWeightBoundaries`. -/
theorem mem_hochschildWeightBoundaries_iff {n w : ℕ} {z : hochschildWeightCycles k R 𝒜 n w} :
    z ∈ hochschildWeightBoundaries k R 𝒜 n w ↔
      ∃ y : hochschildWeightSubmodule k R 𝒜 (n + 1) w,
        hochschildWeightBoundary k R 𝒜 n w y = z.1 :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩⟩

/-- Weight-`w` Hochschild homology `HH_n(R)_w = Z_n(R)_w / B_n(R)_w`. -/
abbrev hochschildWeightHomology (n w : ℕ) :=
  hochschildWeightCycles k R 𝒜 n w ⧸ hochschildWeightBoundaries k R 𝒜 n w

/-- Weight-`w` cyclic boundary `b^λ_{n,w} : C^λ_{n+1}(R)_w → C^λ_n(R)_w`. -/
def cyclicWeightBoundary (n w : ℕ) :
    cyclicWeightChains k R 𝒜 (n + 1) w →ₗ[k] cyclicWeightChains k R 𝒜 n w :=
  (cyclicWeightRelSubmodule k R 𝒜 (n + 1) w).liftQ
    ((cyclicWeightRelSubmodule k R 𝒜 n w).mkQ ∘ₗ hochschildWeightBoundary k R 𝒜 n w) <| by
    rintro x hx
    obtain ⟨u, hu⟩ := (mem_cyclicWeightRelSubmodule_iff k R 𝒜).1 hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      mem_cyclicWeightRelSubmodule_iff]
    refine ⟨⟨barBoundary k R n u.1, barBoundary_mem_hochschildWeightSubmodule k R 𝒜 u.2⟩, ?_⟩
    have hcomm :=
      LinearMap.congr_fun (hochschildBoundary_comp_one_sub_cyclicChainOperator k R n) u.1
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hu] at hcomm
    exact hcomm.symm

/-- Evaluation of `cyclicWeightBoundary` on a quotient class. -/
@[simp]
theorem cyclicWeightBoundary_mk (n w : ℕ) (x : hochschildWeightSubmodule k R 𝒜 (n + 1) w) :
    cyclicWeightBoundary k R 𝒜 n w (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (hochschildWeightBoundary k R 𝒜 n w x) :=
  (rfl)

/-- `b^λ_{n,w} ∘ b^λ_{n+1,w} = 0`. -/
theorem cyclicWeightBoundary_comp_cyclicWeightBoundary (n w : ℕ) :
    cyclicWeightBoundary k R 𝒜 n w ∘ₗ cyclicWeightBoundary k R 𝒜 (n + 1) w = 0 := by
  apply LinearMap.ext; intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [LinearMap.comp_apply, cyclicWeightBoundary_mk, LinearMap.zero_apply]
  have h0 : hochschildWeightBoundary k R 𝒜 n w (hochschildWeightBoundary k R 𝒜 (n + 1) w x) = 0 :=
    LinearMap.congr_fun (hochschildWeightBoundary_comp_hochschildWeightBoundary k R 𝒜 n w) x
  rw [h0, Submodule.Quotient.mk_zero]

/-- Weight-`w` cyclic `n`-cycles. -/
def cyclicWeightCycles : ∀ n : ℕ, (w : ℕ) → Submodule k (cyclicWeightChains k R 𝒜 n w)
  | 0, _ => ⊤
  | n + 1, w => LinearMap.ker (cyclicWeightBoundary k R 𝒜 n w)

/-- Every weight-`w` cyclic `0`-chain is a cycle. -/
theorem cyclicWeightCycles_zero (w : ℕ) : cyclicWeightCycles k R 𝒜 0 w = ⊤ := (rfl)

/-- Weight-`w` cyclic `(n + 1)`-cycles are the kernel of `b^λ_{n,w}`. -/
theorem cyclicWeightCycles_succ (n w : ℕ) :
    cyclicWeightCycles k R 𝒜 (n + 1) w = LinearMap.ker (cyclicWeightBoundary k R 𝒜 n w) :=
  (rfl)

/-- Weight-`w` cyclic boundaries lie in weight-`w` cyclic cycles. -/
theorem cyclicWeightBoundary_mem_cycles (n w : ℕ) (q : cyclicWeightChains k R 𝒜 (n + 1) w) :
    cyclicWeightBoundary k R 𝒜 n w q ∈ cyclicWeightCycles k R 𝒜 n w := by
  cases n with
  | zero => trivial
  | succ m =>
    rw [cyclicWeightCycles_succ, LinearMap.mem_ker]
    exact LinearMap.congr_fun (cyclicWeightBoundary_comp_cyclicWeightBoundary k R 𝒜 m w) q

/-- Weight-`w` cyclic `n`-boundaries. -/
def cyclicWeightBoundaries (n w : ℕ) : Submodule k (cyclicWeightCycles k R 𝒜 n w) :=
  LinearMap.range <| (cyclicWeightBoundary k R 𝒜 n w).codRestrict
    (cyclicWeightCycles k R 𝒜 n w) (cyclicWeightBoundary_mem_cycles k R 𝒜 n w)

/-- Membership in `cyclicWeightBoundaries`. -/
theorem mem_cyclicWeightBoundaries_iff {n w : ℕ} {z : cyclicWeightCycles k R 𝒜 n w} :
    z ∈ cyclicWeightBoundaries k R 𝒜 n w ↔
      ∃ y : cyclicWeightChains k R 𝒜 (n + 1) w, cyclicWeightBoundary k R 𝒜 n w y = z.1 :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩⟩

/-- Weight-`w` cyclic homology `HC_n(R)_w`. -/
abbrev cyclicWeightHomology (n w : ℕ) :=
  cyclicWeightCycles k R 𝒜 n w ⧸ cyclicWeightBoundaries k R 𝒜 n w

/-- Every weight-`w` Hochschild cycle projects to a weight-`w` cyclic cycle. -/
theorem mk_mem_cyclicWeightCycles_of_mem_hochschildWeightCycles {n w : ℕ}
    {x : hochschildWeightSubmodule k R 𝒜 n w} (hx : x ∈ hochschildWeightCycles k R 𝒜 n w) :
    (Submodule.Quotient.mk x : cyclicWeightChains k R 𝒜 n w) ∈ cyclicWeightCycles k R 𝒜 n w := by
  cases n with
  | zero => trivial
  | succ m =>
    rw [hochschildWeightCycles_succ, LinearMap.mem_ker] at hx
    rw [cyclicWeightCycles_succ, LinearMap.mem_ker, cyclicWeightBoundary_mk, hx,
      Submodule.Quotient.mk_zero]

/-- Weight-`w` Connes' `B` operator on cyclic chains `C^λ_n(R)_w → C_{n+1}(R)_w`. -/
def cyclicWeightChainConnesB (n w : ℕ) :
    cyclicWeightChains k R 𝒜 n w →ₗ[k] hochschildWeightSubmodule k R 𝒜 (n + 1) w :=
  (cyclicWeightRelSubmodule k R 𝒜 n w).liftQ
    ((connesChainB k R n).restrict fun _ hx ↦
      connesChainB_mem_hochschildWeightSubmodule k R 𝒜 hx) <| by
    rintro x hx
    obtain ⟨u, hu⟩ := (mem_cyclicWeightRelSubmodule_iff k R 𝒜).1 hx
    rw [LinearMap.mem_ker]; apply Subtype.ext
    change connesChainB k R n x.1 = 0
    rw [← hu]
    exact LinearMap.congr_fun (connesChainB_comp_one_sub_cyclicChainOperator k R n) u.1

/-- Evaluation of `cyclicWeightChainConnesB` on a quotient class. -/
@[simp]
theorem cyclicWeightChainConnesB_mk (n w : ℕ) (x : hochschildWeightSubmodule k R 𝒜 n w) :
    (cyclicWeightChainConnesB k R 𝒜 n w (Submodule.Quotient.mk x) : hochschildChains k R (n + 1)) =
      connesChainB k R n x.1 :=
  (rfl)

/-- Weight-`w` Connes' `B` maps cyclic `n`-cycles to Hochschild `(n + 1)`-cycles. -/
theorem cyclicWeightChainConnesB_mem_cycles (n w : ℕ) (z : cyclicWeightCycles k R 𝒜 n w) :
    cyclicWeightChainConnesB k R 𝒜 n w z.1 ∈ hochschildWeightCycles k R 𝒜 (n + 1) w := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ z.1
  rw [hochschildWeightCycles_succ, LinearMap.mem_ker]; apply Subtype.ext
  rw [hochschildWeightBoundary_apply, ← hx, cyclicWeightChainConnesB_mk]
  cases n with
  | zero => exact LinearMap.congr_fun (hochschildBoundary_comp_connesChainB_zero k R) x.1
  | succ m =>
    have hanticomm := LinearMap.congr_fun (connesChainB_comp_hochschildBoundary_add k R m) x.1
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hanticomm
    have hbx : hochschildWeightBoundary k R 𝒜 m w x ∈ cyclicWeightRelSubmodule k R 𝒜 m w := by
      have hz : Submodule.Quotient.mk x ∈ cyclicWeightCycles k R 𝒜 (m + 1) w := hx ▸ z.2
      rwa [cyclicWeightCycles_succ, LinearMap.mem_ker, cyclicWeightBoundary_mk,
        Submodule.Quotient.mk_eq_zero] at hz
    obtain ⟨u, hu⟩ := (mem_cyclicWeightRelSubmodule_iff k R 𝒜).1 hbx
    have hBbx : connesChainB k R m (hochschildBoundary k R m x.1) = 0 := by
      rw [← hochschildWeightBoundary_apply k R 𝒜 m w x, ← hu]
      exact LinearMap.congr_fun (connesChainB_comp_one_sub_cyclicChainOperator k R m) u.1
    rw [hBbx, zero_add] at hanticomm; exact hanticomm

end WeightSubmodule

section WeightHomologyAPI

variable {k R : Type*} [CommRing k] [Ring R] [Algebra k R] {𝒜 : ℕ → Submodule k R}
  [GradedAlgebra 𝒜]

/-- Quotient class of a weight-`w` Hochschild cycle in `HH_n(R)_w`. -/
def hochschildWeightHomology.mk {n w : ℕ} (z : hochschildWeightCycles k R 𝒜 n w) :
    hochschildWeightHomology k R 𝒜 n w := Submodule.Quotient.mk z

/-- Definitional unfolding of `hochschildWeightHomology.mk`. -/
theorem hochschildWeightHomology.mk_def {n w : ℕ} (z : hochschildWeightCycles k R 𝒜 n w) :
    hochschildWeightHomology.mk z = Submodule.Quotient.mk z := (rfl)

/-- Subtraction of weight-`w` Hochschild homology classes. -/
theorem hochschildWeightHomology.mk_sub {n w : ℕ} (z₁ z₂ : hochschildWeightCycles k R 𝒜 n w) :
    hochschildWeightHomology.mk z₁ - hochschildWeightHomology.mk z₂ =
      hochschildWeightHomology.mk (z₁ - z₂) := (rfl)

/-- A weight-`w` Hochschild cycle class vanishes iff it is a weight-`w` boundary. -/
theorem hochschildWeightHomology.mk_eq_zero_iff {n w : ℕ} (z : hochschildWeightCycles k R 𝒜 n w) :
    hochschildWeightHomology.mk z = 0 ↔
      ∃ y : hochschildWeightSubmodule k R 𝒜 (n + 1) w,
        hochschildWeightBoundary k R 𝒜 n w y = z.1 := by
  rw [hochschildWeightHomology.mk, Submodule.Quotient.mk_eq_zero]
  exact mem_hochschildWeightBoundaries_iff k R 𝒜

/-- Universal descent of linear maps out of `HH_n(R)_w`. -/
def hochschildWeightHomology.desc {n w : ℕ} {M : Type*} [AddCommGroup M] [Module k M]
    (f : hochschildWeightCycles k R 𝒜 n w →ₗ[k] M)
    (hf : ∀ y : hochschildWeightSubmodule k R 𝒜 (n + 1) w,
      f ⟨hochschildWeightBoundary k R 𝒜 n w y,
        hochschildWeightBoundary_mem_cycles k R 𝒜 n w y⟩ = 0) :
    hochschildWeightHomology k R 𝒜 n w →ₗ[k] M :=
  (hochschildWeightBoundaries k R 𝒜 n w).liftQ f <| by rintro _ ⟨y, rfl⟩; exact hf y

/-- Evaluation of `hochschildWeightHomology.desc` on a cycle class. -/
@[simp]
theorem hochschildWeightHomology.desc_mk {n w : ℕ} {M : Type*} [AddCommGroup M] [Module k M]
    (f : hochschildWeightCycles k R 𝒜 n w →ₗ[k] M)
    (hf : ∀ y : hochschildWeightSubmodule k R 𝒜 (n + 1) w,
      f ⟨hochschildWeightBoundary k R 𝒜 n w y,
        hochschildWeightBoundary_mem_cycles k R 𝒜 n w y⟩ = 0)
    (z : hochschildWeightCycles k R 𝒜 n w) :
    hochschildWeightHomology.desc f hf (hochschildWeightHomology.mk z) = f z := (rfl)

/-- Quotient class of a weight-`w` cyclic cycle in `HC_n(R)_w`. -/
def cyclicWeightHomology.mk {n w : ℕ} (z : cyclicWeightCycles k R 𝒜 n w) :
    cyclicWeightHomology k R 𝒜 n w := Submodule.Quotient.mk z

/-- Definitional unfolding of `cyclicWeightHomology.mk`. -/
theorem cyclicWeightHomology.mk_def {n w : ℕ} (z : cyclicWeightCycles k R 𝒜 n w) :
    cyclicWeightHomology.mk z = Submodule.Quotient.mk z := (rfl)

/-- Scalar multiplication on weight-`w` cyclic homology classes. -/
theorem cyclicWeightHomology.mk_smul {n w : ℕ} (c : k) (z : cyclicWeightCycles k R 𝒜 n w) :
    cyclicWeightHomology.mk (c • z) = c • cyclicWeightHomology.mk z := (rfl)

/-- A weight-`w` cyclic cycle class vanishes iff it is a weight-`w` cyclic boundary. -/
theorem cyclicWeightHomology.mk_eq_zero_iff {n w : ℕ} (z : cyclicWeightCycles k R 𝒜 n w) :
    cyclicWeightHomology.mk z = 0 ↔
      ∃ y : cyclicWeightChains k R 𝒜 (n + 1) w, cyclicWeightBoundary k R 𝒜 n w y = z.1 := by
  rw [cyclicWeightHomology.mk, Submodule.Quotient.mk_eq_zero]
  exact mem_cyclicWeightBoundaries_iff k R 𝒜

/-- Universal descent of linear maps out of `HC_n(R)_w`. -/
def cyclicWeightHomology.desc {n w : ℕ} {M : Type*} [AddCommGroup M] [Module k M]
    (f : cyclicWeightCycles k R 𝒜 n w →ₗ[k] M)
    (hf : ∀ y : cyclicWeightChains k R 𝒜 (n + 1) w,
      f ⟨cyclicWeightBoundary k R 𝒜 n w y, cyclicWeightBoundary_mem_cycles k R 𝒜 n w y⟩ = 0) :
    cyclicWeightHomology k R 𝒜 n w →ₗ[k] M :=
  (cyclicWeightBoundaries k R 𝒜 n w).liftQ f <| by rintro _ ⟨y, rfl⟩; exact hf y

/-- Evaluation of `cyclicWeightHomology.desc` on a cycle class. -/
@[simp]
theorem cyclicWeightHomology.desc_mk {n w : ℕ} {M : Type*} [AddCommGroup M] [Module k M]
    (f : cyclicWeightCycles k R 𝒜 n w →ₗ[k] M)
    (hf : ∀ y : cyclicWeightChains k R 𝒜 (n + 1) w,
      f ⟨cyclicWeightBoundary k R 𝒜 n w y, cyclicWeightBoundary_mem_cycles k R 𝒜 n w y⟩ = 0)
    (z : cyclicWeightCycles k R 𝒜 n w) :
    cyclicWeightHomology.desc f hf (cyclicWeightHomology.mk z) = f z := (rfl)

end WeightHomologyAPI

section WeightComparison

variable (k R : Type*) [CommRing k] [Ring R] [Algebra k R] (𝒜 : ℕ → Submodule k R)
  [GradedAlgebra 𝒜]

/-- Surjectivity of `hochschildWeightHomology.mk`. -/
theorem hochschildWeightHomology.mk_surjective (n w : ℕ) : Function.Surjective
    (hochschildWeightHomology.mk (k := k) (R := R) (𝒜 := 𝒜) (n := n) (w := w)) :=
  Submodule.Quotient.mk_surjective _

/-- Surjectivity of `cyclicWeightHomology.mk`. -/
theorem cyclicWeightHomology.mk_surjective (n w : ℕ) : Function.Surjective
    (cyclicWeightHomology.mk (k := k) (R := R) (𝒜 := 𝒜) (n := n) (w := w)) :=
  Submodule.Quotient.mk_surjective _

/-- Canonical projection `I_{n,w} : HH_n(R)_w → HC_n(R)_w`. -/
def hochschildWeightHomology.toCyclic (n w : ℕ) :
    hochschildWeightHomology k R 𝒜 n w →ₗ[k] cyclicWeightHomology k R 𝒜 n w :=
  hochschildWeightHomology.desc
    ((cyclicWeightBoundaries k R 𝒜 n w).mkQ ∘ₗ
      (((cyclicWeightRelSubmodule k R 𝒜 n w).mkQ ∘ₗ
        (hochschildWeightCycles k R 𝒜 n w).subtype).codRestrict
        (cyclicWeightCycles k R 𝒜 n w)
        fun z ↦ mk_mem_cyclicWeightCycles_of_mem_hochschildWeightCycles k R 𝒜 z.2))
    fun y ↦ by
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨Submodule.Quotient.mk y, Subtype.ext (cyclicWeightBoundary_mk k R 𝒜 n w y)⟩

/-- Evaluation of `I_{n,w}` on a Hochschild cycle class. -/
@[simp]
theorem hochschildWeightHomology.toCyclic_mk {n w : ℕ} (z : hochschildWeightCycles k R 𝒜 n w) :
    hochschildWeightHomology.toCyclic k R 𝒜 n w (hochschildWeightHomology.mk z) =
      cyclicWeightHomology.mk ⟨Submodule.Quotient.mk z.1,
        mk_mem_cyclicWeightCycles_of_mem_hochschildWeightCycles k R 𝒜 z.2⟩ :=
  (rfl)

/-- Weight-`w` Connes' connecting homomorphism `B_{n,w} : HC_n(R)_w → HH_{n+1}(R)_w`. -/
def cyclicWeightHomology.connesB (n w : ℕ) :
    cyclicWeightHomology k R 𝒜 n w →ₗ[k] hochschildWeightHomology k R 𝒜 (n + 1) w :=
  cyclicWeightHomology.desc
    ((hochschildWeightBoundaries k R 𝒜 (n + 1) w).mkQ ∘ₗ
      ((cyclicWeightChainConnesB k R 𝒜 n w ∘ₗ (cyclicWeightCycles k R 𝒜 n w).subtype).codRestrict
        (hochschildWeightCycles k R 𝒜 (n + 1) w)
        (cyclicWeightChainConnesB_mem_cycles k R 𝒜 n w)))
    fun y ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨-cyclicWeightChainConnesB k R 𝒜 (n + 1) w (Submodule.Quotient.mk x), ?_⟩
      apply Subtype.ext; apply Subtype.ext
      change hochschildBoundary k R (n + 1) (-connesChainB k R (n + 1) x.1) =
        connesChainB k R n (hochschildBoundary k R n x.1)
      rw [map_neg]
      have h := LinearMap.congr_fun (connesChainB_comp_hochschildBoundary_add k R n) x.1
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
      exact neg_eq_of_add_eq_zero_left h

/-- Evaluation of `B_{n,w}` on a cyclic cycle class. -/
@[simp]
theorem cyclicWeightHomology.connesB_mk {n w : ℕ} (z : cyclicWeightCycles k R 𝒜 n w) :
    cyclicWeightHomology.connesB k R 𝒜 n w (cyclicWeightHomology.mk z) =
      hochschildWeightHomology.mk ⟨cyclicWeightChainConnesB k R 𝒜 n w z.1,
        cyclicWeightChainConnesB_mem_cycles k R 𝒜 n w z⟩ :=
  (rfl)

end WeightComparison

/-! ### Section 2: Euler derivation and Rinehart's contraction operator -/

section Rinehart

variable (k R : Type*) [CommRing k] [Ring R] [Algebra k R]

private abbrev consVec {α : Type*} {n : ℕ} (x : α) (f : Fin n → α) : Fin (n + 1) → α :=
  Fin.cons x f

private theorem update_consVec_zero {α : Type*} {n : ℕ} (x y : α) (f : Fin n → α) :
    Function.update (consVec x f) 0 y = consVec y f := by
  ext m; refine Fin.cases (by simp [consVec]) (fun j ↦ by simp [consVec]) m

private theorem update_consVec_succ {α : Type*} {n : ℕ} (x : α) (f : Fin n → α) (i : Fin n)
    (z : α) : Function.update (consVec x f) i.succ z = consVec x (Function.update f i z) := by
  ext m
  refine Fin.cases (by simp [consVec, Function.update_of_ne (Fin.succ_ne_zero i).symm])
    (fun j ↦ ?_) m
  by_cases hj : j = i
  · subst hj; simp [consVec]
  · simp [consVec, Function.update_of_ne hj,
      Function.update_of_ne fun h ↦ hj (Fin.succ_injective _ h)]

private theorem update_succ_succ {α : Type*} {n : ℕ} (a : Fin (n + 2) → α) (i : Fin n) (z : α) :
    (fun j : Fin n ↦ Function.update a i.succ.succ z j.succ.succ) =
      Function.update (fun j : Fin n ↦ a j.succ.succ) i z := by
  ext j; by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj,
      Function.update_of_ne fun h ↦ hj (Fin.succ_injective _ (Fin.succ_injective _ h))]

private theorem tprod_consVec_add_zero {n : ℕ} (x y : R) (f : Fin n → R) :
    tprod k (consVec (x + y) f) = tprod k (consVec x f) + tprod k (consVec y f) := by
  simpa only [update_consVec_zero] using
    (tprod k : MultilinearMap (RingHom.id k) (fun _ : Fin (n + 1) ↦ R) _).map_update_add
      (consVec x f) 0 x y

private theorem tprod_consVec_smul_zero {n : ℕ} (c : k) (x : R) (f : Fin n → R) :
    tprod k (consVec (c • x) f) = c • tprod k (consVec x f) := by
  simpa only [update_consVec_zero, RingHom.id_apply] using
    (tprod k : MultilinearMap (RingHom.id k) (fun _ : Fin (n + 1) ↦ R) _).map_update_smul
      (consVec x f) 0 c x

/-- Contraction of a Hochschild `(n + 1)`-chain by a linear operator `D : R →ₗ[k] R`, sending
`a_0 ⊗ a_1 ⊗ ⋯ ⊗ a_{n+1}` to `(a_0 · D(a_1)) ⊗ a_2 ⊗ ⋯ ⊗ a_{n+1}`. -/
def derivationContract (D : R →ₗ[k] R) (n : ℕ) :
    hochschildChains k R (n + 1) →ₗ[k] hochschildChains k R n :=
  PiTensorProduct.lift
    { toFun a := tprod k (consVec (a 0 * D (a 1)) fun j : Fin n ↦ a j.succ.succ)
      map_update_add' := by
        intro inst a i x y
        cases Subsingleton.elim inst (instDecidableEqFin (n + 2))
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · simp only [Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm,
            Function.update_of_ne (Fin.succ_ne_zero _), add_mul, tprod_consVec_add_zero]
        · refine Fin.cases ?_ (fun i'' ↦ ?_) i'
          · have hne : ∀ j : Fin n, j.succ.succ ≠ (1 : Fin (n + 2)) := fun j h ↦
              Fin.succ_ne_zero j (Fin.succ_injective _ h)
            simp only [show (Fin.succ (0 : Fin (n + 1)) : Fin (n + 2)) = 1 from rfl,
              Function.update_self, Function.update_of_ne Fin.zero_ne_one,
              Function.update_of_ne (hne _), map_add, mul_add, tprod_consVec_add_zero]
          · have hne1 : (1 : Fin (n + 2)) ≠ i''.succ.succ := fun h ↦
              Fin.succ_ne_zero i'' (Fin.succ_injective _ h.symm)
            simp only [Function.update_of_ne (Fin.succ_ne_zero _).symm, Function.update_of_ne hne1,
              update_succ_succ, ← update_consVec_succ]
            exact (tprod k : MultilinearMap (RingHom.id k)
              (fun _ : Fin (n + 1) ↦ R) _).map_update_add _ _ _ _
      map_update_smul' := by
        intro inst a i c x
        cases Subsingleton.elim inst (instDecidableEqFin (n + 2))
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · simp only [Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm,
            Function.update_of_ne (Fin.succ_ne_zero _), smul_mul_assoc, tprod_consVec_smul_zero,
            RingHom.id_apply]
        · refine Fin.cases ?_ (fun i'' ↦ ?_) i'
          · have hne : ∀ j : Fin n, j.succ.succ ≠ (1 : Fin (n + 2)) := fun j h ↦
              Fin.succ_ne_zero j (Fin.succ_injective _ h)
            simp only [show (Fin.succ (0 : Fin (n + 1)) : Fin (n + 2)) = 1 from rfl,
              Function.update_self, Function.update_of_ne Fin.zero_ne_one,
              Function.update_of_ne (hne _), map_smul, mul_smul_comm, tprod_consVec_smul_zero,
              RingHom.id_apply]
          · have hne1 : (1 : Fin (n + 2)) ≠ i''.succ.succ := fun h ↦
              Fin.succ_ne_zero i'' (Fin.succ_injective _ h.symm)
            simp only [Function.update_of_ne (Fin.succ_ne_zero _).symm, Function.update_of_ne hne1,
              update_succ_succ, ← update_consVec_succ]
            exact (tprod k : MultilinearMap (RingHom.id k)
              (fun _ : Fin (n + 1) ↦ R) _).map_update_smul _ _ _ _ }

/-- Evaluation of `derivationContract` on a pure tensor. -/
@[simp]
theorem derivationContract_tprod (D : R →ₗ[k] R) {n : ℕ} (a : Fin (n + 2) → R) :
    derivationContract k R D n (tprod k a) =
      tprod k (Fin.cons (a 0 * D (a 1)) fun j : Fin n ↦ a j.succ.succ) :=
  PiTensorProduct.lift.tprod a

/-- For any `k`-derivation `D`, `derivationContract D` anticommutes with the Hochschild boundary:
`α_n ∘ b_{n+1} + b_n ∘ α_{n+1} = 0`. -/
theorem derivationContract_comp_hochschildBoundary_add (D : R →ₗ[k] R)
    (hD : ∀ x y : R, D (x * y) = D x * y + x * D y) (n : ℕ) :
    derivationContract k R D n ∘ₗ hochschildBoundary k R (n + 1) +
        hochschildBoundary k R n ∘ₗ derivationContract k R D (n + 1) = 0 := by
  apply PiTensorProduct.ext; ext a
  let v : Fin (n + 2) → R := consVec (a 0 * D (a 1)) (fun j : Fin (n + 1) ↦ a j.succ.succ)
  have hv_eq : derivationContract k R D (n + 1) (tprod k a) = tprod k v :=
    derivationContract_tprod k R D a
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.zero_apply, hv_eq, hochschildBoundary_tprod, map_sum, map_zsmul]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  -- Cancel the last (cyclic) faces:
  have hlast :
      (-1 : ℤ) ^ (n + 2) • derivationContract k R D n
          (tprod k (hochschildFace (Fin.last (n + 2)) a)) +
        (-1 : ℤ) ^ (n + 1) • tprod k (hochschildFace (Fin.last (n + 1)) v) = 0 := by
    rw [derivationContract_tprod, hochschildFace_last, hochschildFace_last]
    have hvec :
        consVec
          ((consVec (a (Fin.last (n + 2)) * a 0) (fun j : Fin (n + 1) ↦ a j.castSucc.succ) 0) *
            D (consVec (a (Fin.last (n + 2)) * a 0) (fun j : Fin (n + 1) ↦ a j.castSucc.succ) 1))
          (fun j : Fin n ↦ consVec (a (Fin.last (n + 2)) * a 0)
            (fun m : Fin (n + 1) ↦ a m.castSucc.succ) j.succ.succ) =
        consVec (v (Fin.last (n + 1)) * v 0) (fun j : Fin n ↦ v j.castSucc.succ) := by
      ext m; refine Fin.cases ?_ (fun j ↦ ?_) m
      · simp only [consVec, v, show (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ from rfl,
          show (Fin.last (n + 1) : Fin (n + 2)) = (Fin.last n).succ from rfl,
          Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, mul_assoc]
        rw [show (Fin.last n : Fin (n + 1)).succ.succ = Fin.last (n + 2) from rfl]; rfl
      · simp [consVec, v]
    change (-1 : ℤ) ^ (n + 2) • tprod k (consVec _ _) +
      (-1 : ℤ) ^ (n + 1) • tprod k (consVec _ _) = 0
    rw [hvec, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
  -- Cancel the initial faces (`i = 0`, `i = 1` on left and `j = 0` on right) via Leibniz:
  have hinit :
      ((-1 : ℤ) ^ 0 • derivationContract k R D n (tprod k (hochschildFace (0 : Fin (n + 3)) a)) +
        (-1 : ℤ) ^ 1 • derivationContract k R D n
          (tprod k (hochschildFace (1 : Fin (n + 3)) a))) +
        (-1 : ℤ) ^ 0 • tprod k (hochschildFace (0 : Fin (n + 2)) v) = 0 := by
    have hf0 : hochschildFace (0 : Fin (n + 3)) a =
        consVec (a 0 * a 1) (fun j : Fin (n + 1) ↦ a j.succ.succ) := by
      change hochschildFace (0 : Fin (n + 2)).castSucc a = _
      rw [hochschildFace_castSucc]; ext m
      refine Fin.cases (by simp [consVec, Fin.contractNth])
        (fun j ↦ by simp [consVec, Fin.contractNth]) m
    have hf1 : hochschildFace (1 : Fin (n + 3)) a =
        consVec (a 0) (consVec (a 1 * a 2) (fun j : Fin n ↦ a j.succ.succ.succ)) := by
      change hochschildFace (1 : Fin (n + 2)).castSucc a = _
      rw [hochschildFace_castSucc]; ext m
      refine Fin.cases (by simp [consVec, Fin.contractNth]) (fun j ↦ ?_) m
      refine Fin.cases (by simp [consVec, Fin.contractNth])
        (fun j' ↦ by simp [consVec, Fin.contractNth]) j
    have hg0 : hochschildFace (0 : Fin (n + 2)) v =
        consVec (a 0 * D (a 1) * a 2) (fun j : Fin n ↦ a j.succ.succ.succ) := by
      change hochschildFace (0 : Fin (n + 1)).castSucc v = _
      rw [hochschildFace_castSucc]; ext m
      refine Fin.cases (by simp [consVec, v, Fin.contractNth])
        (fun j ↦ by simp [consVec, v, Fin.contractNth]) m
    have h1a : (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ := rfl
    rw [hf0, hf1, hg0, derivationContract_tprod, derivationContract_tprod]
    simp only [pow_zero, one_smul, pow_one, neg_smul, consVec, h1a, Fin.cons_zero, Fin.cons_succ]
    have hsplit : tprod k (consVec (a 0 * D (a 1 * a 2)) fun j : Fin n ↦ a j.succ.succ.succ) =
        tprod k (consVec (a 0 * D (a 1) * a 2) fun j : Fin n ↦ a j.succ.succ.succ) +
          tprod k (consVec (a 0 * a 1 * D (a 2)) fun j : Fin n ↦ a j.succ.succ.succ) := by
      rw [show a 0 * D (a 1 * a 2) = a 0 * D (a 1) * a 2 + a 0 * a 1 * D (a 2) by
        rw [hD, mul_add, mul_assoc, mul_assoc], tprod_consVec_add_zero]
    change tprod k (consVec (a 0 * a 1 * D (a 2)) _) +
      -tprod k (consVec (a 0 * D (a 1 * a 2)) _) + tprod k (consVec (a 0 * D (a 1) * a 2) _) = 0
    rw [hsplit]; abel
  -- Cancel the interior faces (`2 ≤ i ≤ n + 1` vs `1 ≤ j ≤ n`):
  have hmid :
      ∑ j : Fin n,
        ((-1 : ℤ) ^ (j.1 + 2) • derivationContract k R D n
            (tprod k (hochschildFace j.succ.succ.castSucc a)) +
          (-1 : ℤ) ^ (j.1 + 1) • tprod k (hochschildFace j.succ.castSucc v)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [derivationContract_tprod, hochschildFace_castSucc, hochschildFace_castSucc]
    have hvec :
        consVec (Fin.contractNth j.succ.succ.castSucc (· * ·) a 0 *
            D (Fin.contractNth j.succ.succ.castSucc (· * ·) a 1))
          (fun m : Fin n ↦ Fin.contractNth j.succ.succ.castSucc (· * ·) a m.succ.succ) =
        Fin.contractNth j.succ.castSucc (· * ·) v := by
      ext m; refine Fin.cases ?_ (fun m' ↦ ?_) m
      · simp [consVec, v, Fin.contractNth]
      · simp only [consVec, Fin.cons_succ]
        by_cases hlt : m'.1 < j.1
        · simp [v, Fin.contractNth, Nat.succ_lt_succ hlt, Nat.succ_lt_succ (Nat.succ_lt_succ hlt)]
        · by_cases heq : m'.1 = j.1
          · simp [v, Fin.contractNth, heq]
          · simp [v, Fin.contractNth, hlt, heq]
    change (-1 : ℤ) ^ (j.1 + 2) • tprod k (consVec _ _) +
      (-1 : ℤ) ^ (j.1 + 1) • tprod k (Fin.contractNth j.succ.castSucc (· * ·) v) = 0
    rw [hvec, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
  rw [Finset.sum_add_distrib] at hmid
  simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last] at hlast hinit ⊢
  rw [show (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) from rfl,
    show (0 : Fin (n + 1)).succ.castSucc = (1 : Fin (n + 3)) from rfl,
    show (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) from rfl]
  calc
    _ = (((-1 : ℤ) ^ 0 • derivationContract k R D n
            (tprod k (hochschildFace (0 : Fin (n + 3)) a)) +
          (-1 : ℤ) ^ 1 • derivationContract k R D n
            (tprod k (hochschildFace (1 : Fin (n + 3)) a))) +
          (-1 : ℤ) ^ 0 • tprod k (hochschildFace (0 : Fin (n + 2)) v)) +
        ((∑ j : Fin n, (-1 : ℤ) ^ (j.1 + 2) •
            derivationContract k R D n (tprod k (hochschildFace j.succ.succ.castSucc a))) +
          ∑ j : Fin n, (-1 : ℤ) ^ (j.1 + 1) • tprod k (hochschildFace j.succ.castSucc v)) +
        ((-1 : ℤ) ^ (n + 2) • derivationContract k R D n
            (tprod k (hochschildFace (Fin.last (n + 2)) a)) +
          (-1 : ℤ) ^ (n + 1) • tprod k (hochschildFace (Fin.last (n + 1)) v)) := by abel
    _ = 0 := by rw [hinit, hmid, hlast, add_zero, add_zero]

variable (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜]

/-- The Euler derivation `D : R →ₗ[k] R` of a `ℕ`-graded algebra, acting by `d • x` on `𝒜 d`. -/
def eulerDeriv : R →ₗ[k] R :=
  (DirectSum.toModule k ℕ R fun i ↦ (i : k) • (𝒜 i).subtype) ∘ₗ
    (DirectSum.decomposeAlgEquiv 𝒜).toAlgHom.toLinearMap

/-- On a homogeneous element `x ∈ 𝒜 d`, `eulerDeriv k R 𝒜 x = d • x`. -/
theorem eulerDeriv_of_mem {d : ℕ} {x : R} (hx : x ∈ 𝒜 d) :
    eulerDeriv k R 𝒜 x = (d : k) • x := by
  change (DirectSum.toModule k ℕ R fun i ↦ (i : k) • (𝒜 i).subtype) (DirectSum.decompose 𝒜 x) = _
  rw [DirectSum.decompose_of_mem 𝒜 hx]
  change (DirectSum.toModule k ℕ R fun i ↦ (i : k) • (𝒜 i).subtype)
    (DirectSum.lof k ℕ (fun i ↦ 𝒜 i) d ⟨x, hx⟩) = _
  rw [DirectSum.toModule_lof]; rfl

/-- The Euler derivation vanishes on `1`. -/
@[simp]
theorem eulerDeriv_one : eulerDeriv k R 𝒜 1 = 0 := by
  rw [eulerDeriv_of_mem k R 𝒜 (SetLike.one_mem_graded 𝒜), Nat.cast_zero, zero_smul]

/-- The Euler derivation satisfies the Leibniz rule. -/
theorem eulerDeriv_mul (x y : R) :
    eulerDeriv k R 𝒜 (x * y) = eulerDeriv k R 𝒜 x * y + x * eulerDeriv k R 𝒜 y := by
  refine DirectSum.Decomposition.inductionOn 𝒜 (motive := fun a ↦
      eulerDeriv k R 𝒜 (a * y) = eulerDeriv k R 𝒜 a * y + a * eulerDeriv k R 𝒜 y)
    (by simp) (fun {i} a ↦ ?_) (fun a b ha hb ↦ by simp only [add_mul, map_add, ha, hb]; abel) x
  refine DirectSum.Decomposition.inductionOn 𝒜 (motive := fun b ↦
      eulerDeriv k R 𝒜 (a.1 * b) = eulerDeriv k R 𝒜 a.1 * b + a.1 * eulerDeriv k R 𝒜 b)
    (by simp) (fun {j} b ↦ ?_) (fun b c hb hc ↦ by simp only [mul_add, map_add, hb, hc]; abel) y
  rw [eulerDeriv_of_mem k R 𝒜 (SetLike.mul_mem_graded a.2 b.2),
    eulerDeriv_of_mem k R 𝒜 a.2, eulerDeriv_of_mem k R 𝒜 b.2,
    Nat.cast_add, add_smul, smul_mul_assoc, mul_smul_comm]

/-- The Euler derivation preserves every homogeneous component `𝒜 d`. -/
theorem eulerDeriv_mem_grade {d : ℕ} {x : R} (hx : x ∈ 𝒜 d) : eulerDeriv k R 𝒜 x ∈ 𝒜 d := by
  rw [eulerDeriv_of_mem k R 𝒜 hx]; exact Submodule.smul_mem _ _ hx

/-- Rinehart's Euler contraction operator `α_n : C_{n+1}(R) → C_n(R)`. -/
def rinehartAlpha (n : ℕ) : hochschildChains k R (n + 1) →ₗ[k] hochschildChains k R n :=
  derivationContract k R (eulerDeriv k R 𝒜) n

/-- Evaluation of `rinehartAlpha` on a pure tensor. -/
@[simp]
theorem rinehartAlpha_tprod {n : ℕ} (a : Fin (n + 2) → R) :
    rinehartAlpha k R 𝒜 n (tprod k a) =
      tprod k (Fin.cons (a 0 * eulerDeriv k R 𝒜 (a 1)) fun j : Fin n ↦ a j.succ.succ) :=
  derivationContract_tprod k R (eulerDeriv k R 𝒜) a

/-- `rinehartAlpha` preserves weight-`w` chains. -/
theorem rinehartAlpha_mem_hochschildWeightSubmodule {n w : ℕ}
    {x : hochschildChains k R (n + 1)} (hx : x ∈ hochschildWeightSubmodule k R 𝒜 (n + 1) w) :
    rinehartAlpha k R 𝒜 n x ∈ hochschildWeightSubmodule k R 𝒜 n w := by
  refine linearMap_mem_hochschildWeightSubmodule k R 𝒜 (rinehartAlpha k R 𝒜 n)
    (fun r d hr hd ↦ ?_) hx
  rw [rinehartAlpha_tprod]
  refine tprod_mem_hochschildWeightSubmodule k R 𝒜
    (d := Fin.cons (d 0 + d 1) fun j : Fin n ↦ d j.succ.succ)
    (Fin.cases (by simpa using SetLike.mul_mem_graded (hr 0) (eulerDeriv_mem_grade k R 𝒜 (hr 1)))
      (fun j ↦ by simpa using hr j.succ.succ))
    (by rw [Fin.sum_univ_succ, ← hd, Fin.sum_univ_succ, Fin.sum_univ_succ]; simp [add_assoc])

/-- Rinehart's operator anticommutes with the Hochschild boundary:
`α_n ∘ b_{n+1} + b_n ∘ α_{n+1} = 0`. -/
theorem rinehartAlpha_comp_hochschildBoundary_add (n : ℕ) :
    rinehartAlpha k R 𝒜 n ∘ₗ hochschildBoundary k R (n + 1) +
        hochschildBoundary k R n ∘ₗ rinehartAlpha k R 𝒜 (n + 1) = 0 :=
  derivationContract_comp_hochschildBoundary_add k R (eulerDeriv k R 𝒜)
    (eulerDeriv_mul k R 𝒜) n

/-- `α_n ∘ t_{n+1} ∘ s_n = 0` because `t_{n+1} ∘ s_n` places `1` in slot `1` and `D(1) = 0`. -/
theorem rinehartAlpha_comp_cyclic_comp_barChainContraction (n : ℕ) :
    rinehartAlpha k R 𝒜 n ∘ₗ cyclicChainOperator k R (n + 1) ∘ₗ barChainContraction k R n = 0 := by
  apply PiTensorProduct.ext; ext a
  let w : Fin (n + 2) → R := consVec (1 : R) a
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    barChainContraction_tprod, cyclicChainOperator_tprod, map_zsmul, rinehartAlpha_tprod]
  have hrot1 : (finRotate (n + 2)).symm (1 : Fin (n + 2)) = 0 := by
    apply (finRotate (n + 2)).injective
    rw [Equiv.apply_symm_apply]; ext
    have hpow := Fin.coe_finRotate_pow (n := n + 2) (k := 1) (0 : Fin (n + 2))
    simp [pow_one, Nat.mod_eq_of_lt (show 1 < n + 2 by omega)] at hpow ⊢
  change (-1 : ℤ) ^ (n + 1) • tprod k (consVec
      (w ((finRotate (n + 2)).symm 0) * eulerDeriv k R 𝒜 (w ((finRotate (n + 2)).symm 1)))
      fun j : Fin n ↦ w ((finRotate (n + 2)).symm j.succ.succ)) = 0
  rw [hrot1, show w 0 = 1 from rfl, eulerDeriv_one, mul_zero,
    (tprod k : MultilinearMap (RingHom.id k) (fun _ : Fin (n + 1) ↦ R) _).map_coord_zero 0 rfl,
    zsmul_zero]

private theorem rinehartAlpha_barChainContraction_of_mem {n d0 : ℕ} {s : Fin (n + 1) → R}
    (hs0 : s 0 ∈ 𝒜 d0) :
    rinehartAlpha k R 𝒜 n (barChainContraction k R n (tprod k s)) = (d0 : k) • tprod k s := by
  let w : Fin (n + 2) → R := consVec (1 : R) s
  rw [barChainContraction_tprod, rinehartAlpha_tprod]
  have h1 : w (1 : Fin (n + 2)) = s 0 := rfl
  change tprod k (consVec (w 0 * eulerDeriv k R 𝒜 (w 1)) fun j : Fin n ↦ w j.succ.succ) = _
  rw [h1, show w 0 = 1 from rfl, one_mul, eulerDeriv_of_mem k R 𝒜 hs0]
  have hvec : (consVec ((d0 : k) • s 0) fun j : Fin n ↦ w j.succ.succ) =
      consVec ((d0 : k) • s 0) (fun j : Fin n ↦ s j.succ) := by
    ext m; refine Fin.cases (by simp [consVec]) (fun j ↦ by simp [consVec, w]) m
  have hs_eq : consVec (s 0) (fun j : Fin n ↦ s j.succ) = s := by
    ext m; refine Fin.cases (by simp [consVec]) (fun j ↦ by simp [consVec]) m
  rw [hvec, tprod_consVec_smul_zero, hs_eq]

omit [GradedAlgebra 𝒜] in
private theorem cyclicChainOperator_pow_sub_self_mem_rel {n w : ℕ} (m : ℕ)
    (x : hochschildWeightSubmodule k R 𝒜 n w) :
    (⟨(cyclicChainOperator k R n ^ m) x.1 - x.1,
      sub_mem (cyclicChainOperator_pow_mem_hochschildWeightSubmodule k R 𝒜 m x.2) x.2⟩ :
        hochschildWeightSubmodule k R 𝒜 n w) ∈ cyclicWeightRelSubmodule k R 𝒜 n w := by
  refine (mem_cyclicWeightRelSubmodule_iff k R 𝒜).2
    ⟨-∑ j ∈ Finset.range m, ⟨(cyclicChainOperator k R n ^ j) x.1,
      cyclicChainOperator_pow_mem_hochschildWeightSubmodule k R 𝒜 j x.2⟩, ?_⟩
  simp only [Submodule.coe_neg, Submodule.coe_sum, map_neg, map_sum,
    LinearMap.sub_apply, one_apply_eq_self]
  have htel : ∑ j ∈ Finset.range m,
      ((cyclicChainOperator k R n ^ j) x.1 -
        cyclicChainOperator k R n ((cyclicChainOperator k R n ^ j) x.1)) =
      x.1 - (cyclicChainOperator k R n ^ m) x.1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ', mul_apply_eq_comp]; abel
  rw [htel, neg_sub]

/-- Rinehart's homotopy identity on weight-`w` chains: for `x ∈ C_n(R)_w`,
`α_n(B_n x) - w • x ∈ im((1 - t_n)|_{C_n(R)_w})`. -/
theorem rinehartAlpha_connesChainB_sub_smul_mem {n w : ℕ}
    (x : hochschildWeightSubmodule k R 𝒜 n w) :
    (⟨rinehartAlpha k R 𝒜 n (connesChainB k R n x.1) - (w : k) • x.1,
      sub_mem (rinehartAlpha_mem_hochschildWeightSubmodule k R 𝒜
        (connesChainB_mem_hochschildWeightSubmodule k R 𝒜 x.2))
        (Submodule.smul_mem _ _ x.2)⟩ : hochschildWeightSubmodule k R 𝒜 n w) ∈
      cyclicWeightRelSubmodule k R 𝒜 n w := by
  let g : hochschildChains k R n →ₗ[k] hochschildChains k R n :=
    rinehartAlpha k R 𝒜 n ∘ₗ connesChainB k R n - (w : k) • LinearMap.id
  let S : Submodule k (hochschildChains k R n) :=
    (cyclicWeightRelSubmodule k R 𝒜 n w).map (hochschildWeightSubmodule k R 𝒜 n w).subtype
  have hmemS : g x.1 ∈ S := by
    refine Submodule.span_induction (p := fun y _ ↦ g y ∈ S) ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) x.2
    rintro _ ⟨r, d, hr, hd, rfl⟩
    have hrmem := tprod_mem_hochschildWeightSubmodule k R 𝒜 hr hd
    have hαB : rinehartAlpha k R 𝒜 n (connesChainB k R n (tprod k r)) =
        rinehartAlpha k R 𝒜 n (barChainContraction k R n (cyclicChainNorm k R n (tprod k r))) := by
      rw [connesChainB_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        one_apply_eq_self, map_sub]
      have h0 := LinearMap.congr_fun
        (rinehartAlpha_comp_cyclic_comp_barChainContraction k R 𝒜 n)
        (cyclicChainNorm k R n (tprod k r))
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0; rw [h0, sub_zero]
    let p : Fin (n + 1) → Fin (n + 1) := fun j ↦ (finRotate (n + 1) ^ j.1).symm 0
    have hp_bij : Function.Bijective p := by
      rw [← Finite.injective_iff_bijective]; intro i j hij
      have h1 : (finRotate (n + 1) ^ i.1) (p i) = 0 := Equiv.apply_symm_apply _ _
      have h2 : (finRotate (n + 1) ^ j.1) (p i) = 0 := by rw [hij]; exact Equiv.apply_symm_apply _ _
      have hv1 : ((p i : ℕ) + i.1) % (n + 1) = 0 := by rw [← Fin.coe_finRotate_pow, h1]; rfl
      have hv2 : ((p i : ℕ) + j.1) % (n + 1) = 0 := by rw [← Fin.coe_finRotate_pow, h2]; rfl
      have huniq : ∀ x : Fin (n + 1), ((p i : ℕ) + x.1) % (n + 1) = 0 →
          if (p i : ℕ) = 0 then x.1 = 0 else (p i : ℕ) + x.1 = n + 1 := fun x hx ↦ by
        split_ifs with hp0
        · simpa [hp0, Nat.mod_eq_of_lt x.2] using hx
        · have hge : n + 1 ≤ (p i : ℕ) + x.1 := by
            by_contra hlt; have hlt' : (p i : ℕ) + x.1 < n + 1 := Nat.lt_of_not_ge hlt
            rw [Nat.mod_eq_of_lt hlt'] at hx; omega
          have hsub : ((p i : ℕ) + x.1 - (n + 1)) % (n + 1) = 0 := by
            rw [← Nat.add_mod_right, Nat.sub_add_cancel hge]; exact hx
          have hlt2 : (p i : ℕ) + x.1 - (n + 1) < n + 1 := by have := (p i).2; have := x.2; omega
          rw [Nat.mod_eq_of_lt hlt2] at hsub; omega
      have hu1 := huniq i hv1; have hu2 := huniq j hv2
      apply Fin.ext; split_ifs at hu1 hu2 <;> omega
    have hw_sum : (w : k) = ∑ j : Fin (n + 1), (d (p j) : k) := by
      rw [← hd, Nat.cast_sum]; exact (Fintype.sum_bijective p hp_bij _ _ fun _ ↦ rfl).symm
    have hterm : ∀ j : Fin (n + 1),
        rinehartAlpha k R 𝒜 n (barChainContraction k R n
          ((cyclicChainOperator k R n ^ j.1) (tprod k r))) =
        (d (p j) : k) • (cyclicChainOperator k R n ^ j.1) (tprod k r) := fun j ↦ by
      rw [cyclicChainOperator_pow_tprod, map_zsmul, map_zsmul,
        rinehartAlpha_barChainContraction_of_mem k R 𝒜 (hr (p j)), smul_comm]
    have hdiff : g (tprod k r) = ∑ j : Fin (n + 1), (d (p j) : k) •
        ((cyclicChainOperator k R n ^ j.1) (tprod k r) - tprod k r) := by
      change rinehartAlpha k R 𝒜 n (connesChainB k R n (tprod k r)) - (w : k) • tprod k r = _
      rw [hαB, cyclicChainNorm_def, LinearMap.coe_sum, Finset.sum_apply, map_sum, map_sum,
        hw_sum, Finset.sum_smul, ← Fin.sum_univ_eq_sum_range (fun m ↦ rinehartAlpha k R 𝒜 n
          (barChainContraction k R n ((cyclicChainOperator k R n ^ m) (tprod k r)))),
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hterm j, smul_sub]
    rw [hdiff]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _
      ⟨⟨_, sub_mem (cyclicChainOperator_pow_mem_hochschildWeightSubmodule k R 𝒜 j.1 hrmem) hrmem⟩,
        cyclicChainOperator_pow_sub_self_mem_rel k R 𝒜 j.1 ⟨tprod k r, hrmem⟩, rfl⟩
  obtain ⟨y, hy, hyeq⟩ := hmemS
  rw [show (⟨rinehartAlpha k R 𝒜 n (connesChainB k R n x.1) - (w : k) • x.1,
      sub_mem (rinehartAlpha_mem_hochschildWeightSubmodule k R 𝒜
        (connesChainB_mem_hochschildWeightSubmodule k R 𝒜 x.2)) (Submodule.smul_mem _ _ x.2)⟩ :
      hochschildWeightSubmodule k R 𝒜 n w) = y from Subtype.ext hyeq.symm]
  exact hy

end Rinehart

end TauCeti
