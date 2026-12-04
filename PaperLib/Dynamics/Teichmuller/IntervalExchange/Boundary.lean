module

public import PaperLib.Dynamics.Teichmuller.IntervalExchange.Induction

/-!
# Singularity Permutation, Intersection-Matrix Kernel, and Boundary Operator for IETs

Foundations (under standard Lean axioms) for the singularity permutation `σ`, explicit `ker(Ω^π)`
basis indexed by
`σ`-orbits (`dim ker(Ω^π) + 1 = κ`), and the boundary operator `ℬ` for interval exchange
transformations (IETs), affine interval exchange transformations (AIETs), and generalized interval
exchange transformations (GIETs), including coboundary (`C^1`-conjugacy) invariance, swap symmetry,
Rauzy–Veech invariance, the AIET orthogonal-projection characterization, and a nontrivial `Fin 3`
witness.

## Main declarations

* `Dynamics.ietMonodromy`, `Dynamics.ietSingularityPerm`, `Dynamics.ietSingularityOrbit`,
  `Dynamics.ietOrbitSet`, `Dynamics.ietSingularityVec`,
  `Dynamics.ietIntersectionMatrix_mulVec_ietSingularityVec`, `Dynamics.sum_ietSingularityVec`,
  `Dynamics.linearIndependent_ietSingularityVec`, `Dynamics.mem_ker_ietIntersectionMatrix_iff`,
  `Dynamics.finrank_ker_ietIntersectionMatrix_add_one`.
* `Dynamics.ietSwapEndpointEquiv`, `Dynamics.ietSwapOrbitEquiv`, `Dynamics.ietEndpointJump`,
  `Dynamics.ietBoundaryOp`, `Dynamics.ietBoundaryOp_aiet`, `Dynamics.sum_ietBoundaryOp`,
  `Dynamics.sum_ietBoundaryOp_eq_zero_iff`, `Dynamics.ietBoundaryOp_coboundary_eq_zero`,
  `Dynamics.ietBoundaryOp_c1_conjugate`, `Dynamics.ietBoundaryOp_swap`,
  `Dynamics.rvZeroOrbitEquiv`, `Dynamics.rvZeroLogDL`, `Dynamics.rvZeroLogDR`,
  `Dynamics.ietBoundaryOp_rvZeroPerm`, `Dynamics.ietBoundaryOp_rauzyVeech`,
  `Dynamics.ietKernelSubspace`, `Dynamics.ietBoundaryOp_eq_iff_starProjection_eq`.
* `Dynamics.exists_fin_three_singularity_boundary_and_starProjection_witness`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Dynamics

section SingularityPermAndKernel

variable {𝒜 : Type*} [Fintype 𝒜]

/-- Monodromy permutation `p = π_b ∘ π_t⁻¹` on `Fin (Fintype.card 𝒜)`. -/
def ietMonodromy (π : PermPair 𝒜) : Equiv.Perm (Fin (Fintype.card 𝒜)) := π.top.symm.trans π.bot

lemma ietMonodromy_def (π : PermPair 𝒜) : ietMonodromy π = π.top.symm.trans π.bot := rfl

@[simp, grind =] lemma ietMonodromy_apply (π : PermPair 𝒜) (i : Fin (Fintype.card 𝒜)) :
    ietMonodromy π i = π.bot (π.top.symm i) := rfl

lemma ietMonodromy_symm_apply (π : PermPair 𝒜) (i : Fin (Fintype.card 𝒜)) :
    (ietMonodromy π).symm i = π.top (π.bot.symm i) := rfl

@[simp, grind =] lemma ietMonodromy_swap (π : PermPair 𝒜) :
    ietMonodromy π.swap = (ietMonodromy π)⁻¹ := by ext i; simp [ietMonodromy_def]

/-- Singularity permutation `σ` on `Fin (Fintype.card 𝒜 + 1)` encoding endpoint identifications. -/
def ietSingularityPerm (π : PermPair 𝒜) : Equiv.Perm (Fin (Fintype.card 𝒜 + 1)) where
  toFun := Fin.cases
    (if hc : 0 < Fintype.card 𝒜 then Fin.castSucc ((ietMonodromy π).symm ⟨0, hc⟩) else 0)
    fun k ↦ if hk : (ietMonodromy π k : ℕ) + 1 < Fintype.card 𝒜 then
      Fin.castSucc ((ietMonodromy π).symm ⟨(ietMonodromy π k : ℕ) + 1, hk⟩)
    else Fin.last (Fintype.card 𝒜)
  invFun := Fin.lastCases
    (if hc : 0 < Fintype.card 𝒜 then
      Fin.succ ((ietMonodromy π).symm ⟨Fintype.card 𝒜 - 1, Nat.sub_lt hc Nat.one_pos⟩)
    else 0)
    fun i ↦ if hpi : 0 < (ietMonodromy π i : ℕ) then
      Fin.succ ((ietMonodromy π).symm ⟨(ietMonodromy π i : ℕ) - 1,
        by have := (ietMonodromy π i).isLt; omega⟩)
    else 0
  left_inv j := by
    cases j using Fin.cases with
    | zero =>
      dsimp only; rw [Fin.cases_zero]; by_cases hc : 0 < Fintype.card 𝒜
      · simp only [hc, ↓reduceDIte, Fin.lastCases_castSucc]
        have h0 : (ietMonodromy π ((ietMonodromy π).symm ⟨0, hc⟩) : ℕ) = 0 := by simp
        simp only [h0, lt_self_iff_false, ↓reduceDIte]
      · have : Subsingleton (Fin (Fintype.card 𝒜 + 1)) :=
          ⟨fun a b ↦ Fin.ext (by have := Nat.eq_zero_of_not_pos hc; omega)⟩
        exact Subsingleton.elim _ _
    | succ k =>
      dsimp only; rw [Fin.cases_succ]; have hcard : 0 < Fintype.card 𝒜 := Nat.zero_lt_of_lt k.isLt
      by_cases hk : (ietMonodromy π k : ℕ) + 1 < Fintype.card 𝒜
      · simp only [hk, ↓reduceDIte, Fin.lastCases_castSucc]
        have hpos : 0 < (ietMonodromy π ((ietMonodromy π).symm
            ⟨(ietMonodromy π k : ℕ) + 1, hk⟩) : ℕ) := by simp
        simp only [hpos, ↓reduceDIte]; congr 1
        apply (ietMonodromy π).injective; rw [Equiv.apply_symm_apply]; ext; simp
      · have hpk : (ietMonodromy π k : ℕ) = Fintype.card 𝒜 - 1 := by
          have := (ietMonodromy π k).isLt; omega
        simp only [hk, ↓reduceDIte, Fin.lastCases_last, hcard]; congr 1
        apply (ietMonodromy π).injective; rw [Equiv.apply_symm_apply]; exact Fin.ext hpk.symm
  right_inv j := by
    cases j using Fin.lastCases with
    | last =>
      dsimp only; rw [Fin.lastCases_last]; by_cases hc : 0 < Fintype.card 𝒜
      · simp only [hc, ↓reduceDIte, Fin.cases_succ]
        have hnot : ¬ (ietMonodromy π ((ietMonodromy π).symm
            ⟨Fintype.card 𝒜 - 1, Nat.sub_lt hc Nat.one_pos⟩) : ℕ) + 1 < Fintype.card 𝒜 := by
          simp; omega
        simp only [hnot, ↓reduceDIte]
      · have : Subsingleton (Fin (Fintype.card 𝒜 + 1)) :=
          ⟨fun a b ↦ Fin.ext (by have := Nat.eq_zero_of_not_pos hc; omega)⟩
        exact Subsingleton.elim _ _
    | cast i =>
      dsimp only; rw [Fin.lastCases_castSucc]
      have hcard : 0 < Fintype.card 𝒜 := Nat.zero_lt_of_lt i.isLt
      by_cases hpi : 0 < (ietMonodromy π i : ℕ)
      · simp only [hpi, ↓reduceDIte, Fin.cases_succ]
        have hlt : (ietMonodromy π ((ietMonodromy π).symm
            ⟨(ietMonodromy π i : ℕ) - 1, by have := (ietMonodromy π i).isLt; omega⟩) : ℕ) + 1 <
            Fintype.card 𝒜 := by
          simp; have := (ietMonodromy π i).isLt; omega
        simp only [hlt, ↓reduceDIte]; congr 1
        apply (ietMonodromy π).injective
        rw [Equiv.apply_symm_apply]; ext
        simp only [Equiv.apply_symm_apply, Fin.val_mk]; omega
      · have hi0 : (⟨0, hcard⟩ : Fin _) = ietMonodromy π i :=
          Fin.ext (Nat.eq_zero_of_not_pos hpi).symm
        simp only [hpi, ↓reduceDIte, Fin.cases_zero, hcard, hi0, Equiv.symm_apply_apply]

lemma ietSingularityPerm_zero [Nonempty 𝒜] (π : PermPair 𝒜) :
    ietSingularityPerm π 0 = Fin.castSucc ((ietMonodromy π).symm ⟨0, Fintype.card_pos⟩) := by
  dsimp only [ietSingularityPerm, Equiv.coe_fn_mk]; rw [Fin.cases_zero]
  simp only [Fintype.card_pos, ↓reduceDIte]

lemma ietSingularityPerm_succ_of_lt (π : PermPair 𝒜) {k : Fin (Fintype.card 𝒜)}
    (hk : (ietMonodromy π k : ℕ) + 1 < Fintype.card 𝒜) :
    ietSingularityPerm π (Fin.succ k) =
      Fin.castSucc ((ietMonodromy π).symm ⟨(ietMonodromy π k : ℕ) + 1, hk⟩) := by
  dsimp only [ietSingularityPerm, Equiv.coe_fn_mk]; rw [Fin.cases_succ]; simp only [hk, ↓reduceDIte]

lemma ietSingularityPerm_succ_of_last (π : PermPair 𝒜) {k : Fin (Fintype.card 𝒜)}
    (hk : (ietMonodromy π k : ℕ) + 1 = Fintype.card 𝒜) :
    ietSingularityPerm π (Fin.succ k) = Fin.last (Fintype.card 𝒜) := by
  dsimp only [ietSingularityPerm, Equiv.coe_fn_mk]; rw [Fin.cases_succ]
  simp only [show ¬ (ietMonodromy π k : ℕ) + 1 < Fintype.card 𝒜 by omega, ↓reduceDIte]

/-- Quotient of endpoint indices `Fin (|𝒜| + 1)` into orbits of `ietSingularityPerm π`. -/
abbrev ietSingularityOrbit (π : PermPair 𝒜) : Type _ :=
  Quotient (Equiv.Perm.SameCycle.setoid (ietSingularityPerm π))

noncomputable instance instFintypeIetSingularityOrbit (π : PermPair 𝒜) :
    Fintype (ietSingularityOrbit π) := by
  classical exact Fintype.ofSurjective (Quotient.mk _) Quotient.mk_surjective

instance instNonemptyIetSingularityOrbit (π : PermPair 𝒜) : Nonempty (ietSingularityOrbit π) :=
  ⟨⟦0⟧⟩

/-- Set of endpoint indices belonging to a `σ`-orbit `O`. -/
def ietOrbitSet (π : PermPair 𝒜) (O : ietSingularityOrbit π) : Set (Fin (Fintype.card 𝒜 + 1)) :=
  {j | ⟦j⟧ = O}

lemma ietOrbitSet_def (π : PermPair 𝒜) (O : ietSingularityOrbit π) :
    ietOrbitSet π O = {j | ⟦j⟧ = O} := rfl

@[simp, grind =] lemma mem_ietOrbitSet_iff {π : PermPair 𝒜} {O : ietSingularityOrbit π}
    {j : Fin (Fintype.card 𝒜 + 1)} : j ∈ ietOrbitSet π O ↔ ⟦j⟧ = O := Iff.rfl

lemma mem_ietOrbitSet_singularityPerm_iff (π : PermPair 𝒜) (O : ietSingularityOrbit π)
    (j : Fin (Fintype.card 𝒜 + 1)) :
    ietSingularityPerm π j ∈ ietOrbitSet π O ↔ j ∈ ietOrbitSet π O := by
  rw [mem_ietOrbitSet_iff, mem_ietOrbitSet_iff,
    show (⟦ietSingularityPerm π j⟧ : ietSingularityOrbit π) = ⟦j⟧ from
      Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl)]

private lemma sameCycle_const {α β : Type*} {τ : Equiv.Perm α} {f : α → β}
    (hf : ∀ x, f (τ x) = f x) {x y : α} (h : τ.SameCycle x y) : f x = f y := by
  obtain ⟨n, rfl⟩ := h; induction n using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hf, ih]
  | pred k ih =>
    have hstep : (τ ^ (-(k : ℤ) - 1)) x = τ.symm ((τ ^ (-(k : ℤ))) x) := by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]; rfl
    rw [hstep, ← hf (τ.symm _), Equiv.apply_symm_apply, ih]

/-- Homological cycle vector `λ(O) ∈ ℝ^𝒜` associated to `O ⊆ {0, ..., |𝒜|}`. -/
noncomputable def ietSingularityVec (π : PermPair 𝒜) (O : Set (Fin (Fintype.card 𝒜 + 1)))
    (α : 𝒜) : ℝ :=
  let := Classical.propDecidable
  (if Fin.castSucc (π.top α) ∈ O then (1 : ℝ) else 0) -
    (if Fin.succ (π.top α) ∈ O then 1 else 0)

lemma ietSingularityVec_def (π : PermPair 𝒜) (O : Set (Fin (Fintype.card 𝒜 + 1))) :
    ietSingularityVec π O = fun α ↦
      (let := Classical.propDecidable
       (if Fin.castSucc (π.top α) ∈ O then (1 : ℝ) else 0) -
         (if Fin.succ (π.top α) ∈ O then 1 else 0)) := rfl

lemma ietSingularityVec_apply (π : PermPair 𝒜) (O : Set (Fin (Fintype.card 𝒜 + 1))) (α : 𝒜) :
    ietSingularityVec π O α =
      (let := Classical.propDecidable
       (if Fin.castSucc (π.top α) ∈ O then (1 : ℝ) else 0) -
         (if Fin.succ (π.top α) ∈ O then 1 else 0)) := rfl

private lemma sum_fin_lt_telescope {d : ℕ} (g : Fin (d + 1) → ℝ) :
    ∀ n (hn : n ≤ d),
      (∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) < n),
        (g (Fin.castSucc k) - g (Fin.succ k))) = g 0 - g ⟨n, Nat.lt_succ_of_le hn⟩ := fun n hn ↦ by
  induction n with
  | zero => simp
  | succ m ih =>
    let km : Fin d := ⟨m, hn⟩
    have hflt : (Finset.univ.filter fun k : Fin d ↦ (k : ℕ) < m + 1) =
        insert km (Finset.univ.filter fun k : Fin d ↦ (k : ℕ) < m) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; change (k : ℕ) < m + 1 ↔ (k : ℕ) = m ∨ (k : ℕ) < m; omega
    rw [hflt, Finset.sum_insert (by simp [km]), ih (Nat.le_of_succ_le hn),
      show Fin.castSucc km = ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ from rfl,
      show Fin.succ km = ⟨m + 1, Nat.lt_succ_of_le hn⟩ from rfl]; ring

/-- Every `σ`-invariant subset `O ⊆ Fin (|𝒜| + 1)` satisfies `Ω^π *ᵥ λ(O) = 0`. -/
theorem ietIntersectionMatrix_mulVec_ietSingularityVec (π : PermPair 𝒜)
    {O : Set (Fin (Fintype.card 𝒜 + 1))} (hO : ∀ j, ietSingularityPerm π j ∈ O ↔ j ∈ O) :
    (ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) *ᵥ ietSingularityVec π O = 0 := by
  classical
  ext α; rw [← ietTranslationVec_def, ietTranslationVec_apply, Pi.zero_apply]
  let ind : Fin (Fintype.card 𝒜 + 1) → ℝ := fun j ↦ if j ∈ O then 1 else 0
  have hind_σ : ∀ j, ind (ietSingularityPerm π j) = ind j := fun j ↦ by simp only [ind, hO j]
  have htop_sum : ietTopLeft π (ietSingularityVec π O) α =
      ind 0 - ind (Fin.castSucc (π.top α)) := by
    rw [ietTopLeft_def]
    have hre : ∑ β with π.top β < π.top α, ietSingularityVec π O β =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card 𝒜) ↦ (k : ℕ) < (π.top α : ℕ)),
          (ind (Fin.castSucc k) - ind (Fin.succ k)) :=
      Finset.sum_bij (fun β _ ↦ π.top β)
        (fun _ hβ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.lt_def.mp (Finset.mem_filter.mp hβ).2⟩)
        (fun _ _ _ _ h ↦ π.top.injective h)
        (fun k hk ↦ ⟨π.top.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.lt_def.mpr (by rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hk).2)⟩,
          Equiv.apply_symm_apply _ _⟩)
        (fun _ _ ↦ by rw [ietSingularityVec_apply])
    rw [hre, sum_fin_lt_telescope ind (π.top α : ℕ) (π.top α).isLt.le]; rfl
  have hbot_sum : ietTopLeft π.swap (ietSingularityVec π O) α =
      ind 0 - ind (Fin.castSucc (π.top α)) := by
    rw [ietTopLeft_def, PermPair.swap_top]
    let gBot : Fin (Fintype.card 𝒜 + 1) → ℝ := fun n ↦
      if h : (n : ℕ) < Fintype.card 𝒜 then
        ind (Fin.castSucc ((ietMonodromy π).symm ⟨n, h⟩))
      else ind (Fin.last (Fintype.card 𝒜))
    have hre : ∑ β with π.bot β < π.bot α, ietSingularityVec π O β =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (Fintype.card 𝒜) ↦ (r : ℕ) < (π.bot α : ℕ)),
          (gBot (Fin.castSucc r) - gBot (Fin.succ r)) :=
      Finset.sum_bij (fun β _ ↦ π.bot β)
        (fun _ hβ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.lt_def.mp (Finset.mem_filter.mp hβ).2⟩)
        (fun _ _ _ _ h ↦ π.bot.injective h)
        (fun r hr ↦ ⟨π.bot.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.lt_def.mpr (by rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hr).2)⟩,
          Equiv.apply_symm_apply _ _⟩)
        (fun β _ ↦ by
          have h1 : gBot (Fin.castSucc (π.bot β)) = ind (Fin.castSucc (π.top β)) := by
            simp only [gBot, Fin.val_castSucc, (π.bot β).isLt, ↓reduceDIte]
            congr 2; rw [Fin.eta, ietMonodromy_symm_apply, Equiv.symm_apply_apply]
          have h2 : gBot (Fin.succ (π.bot β)) = ind (Fin.succ (π.top β)) := by
            rw [← hind_σ (Fin.succ (π.top β))]
            have hp : ietMonodromy π (π.top β) = π.bot β := by
              rw [ietMonodromy_apply, Equiv.symm_apply_apply]
            by_cases hr1 : (π.bot β : ℕ) + 1 < Fintype.card 𝒜
            · rw [ietSingularityPerm_succ_of_lt π (by rw [hp]; exact hr1)]
              simp only [gBot, Fin.val_succ, hr1, ↓reduceDIte]; congr 3; ext; simp only [hp]
            · rw [ietSingularityPerm_succ_of_last π (by rw [hp]; have := (π.bot β).isLt; omega)]
              simp only [gBot, Fin.val_succ, hr1, ↓reduceDIte]
          rw [h1, h2]; simp only [ietSingularityVec_apply, ind])
    rw [hre, sum_fin_lt_telescope gBot (π.bot α : ℕ) (π.bot α).isLt.le]
    have hg0 : gBot 0 = ind 0 := by
      have : Nonempty 𝒜 := ⟨α⟩
      simp only [gBot, Fin.val_zero, Fintype.card_pos, ↓reduceDIte]
      rw [← ietSingularityPerm_zero π, hind_σ]
    have hfin : gBot ⟨(π.bot α : ℕ), Nat.lt_succ_of_le (π.bot α).isLt.le⟩ =
        ind (Fin.castSucc (π.top α)) := by
      simp only [gBot, (π.bot α).isLt, ↓reduceDIte]
      congr 2; rw [Fin.eta, ietMonodromy_symm_apply, Equiv.symm_apply_apply]
    rw [hg0, hfin]
  rw [hbot_sum, htop_sum, sub_self]

lemma ietIntersectionMatrix_mulVec_orbit (π : PermPair 𝒜) (O : ietSingularityOrbit π) :
    (ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) *ᵥ
      ietSingularityVec π (ietOrbitSet π O) = 0 :=
  ietIntersectionMatrix_mulVec_ietSingularityVec π (mem_ietOrbitSet_singularityPerm_iff π O)

/-- The singularity cycle vectors sum to zero over all `σ`-orbits: `∑_O λ(O) = 0`. -/
theorem sum_ietSingularityVec (π : PermPair 𝒜) :
    ∑ O : ietSingularityOrbit π, ietSingularityVec π (ietOrbitSet π O) = 0 := by
  classical
  ext α; simp only [Finset.sum_apply, Pi.zero_apply, ietSingularityVec_apply,
    Finset.sum_sub_distrib, mem_ietOrbitSet_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    sub_self]

private lemma sum_nonZeroOrbit_eq (π : PermPair 𝒜) [DecidableEq (ietSingularityOrbit π)]
    (c : ietSingularityOrbit π → ℝ) (hc0 : c ⟦0⟧ = 0) (j : Fin (Fintype.card 𝒜 + 1)) :
    (∑ O : {O : ietSingularityOrbit π // O ≠ ⟦0⟧}, if ⟦j⟧ = O.1 then c O.1 else 0) = c ⟦j⟧ := by
  by_cases hj : (⟦j⟧ : ietSingularityOrbit π) = ⟦0⟧
  · rw [hj, hc0]
    exact Finset.sum_eq_zero fun O _ ↦ ite_eq_right_iff.mpr fun h ↦ (O.2 h.symm).elim
  · rw [Finset.sum_eq_single ⟨⟦j⟧, hj⟩ (fun O _ hne ↦ ite_eq_right_iff.mpr fun h ↦
      False.elim (hne (Subtype.ext h.symm))) (by simp)]; simp

/-- The singularity cycle vectors `{λ(O) | O ≠ ⟦0⟧}` are linearly independent in `ℝ^𝒜`. -/
theorem linearIndependent_ietSingularityVec (π : PermPair 𝒜) :
    LinearIndependent ℝ
      (fun O : {O : ietSingularityOrbit π // O ≠ ⟦0⟧} ↦
        ietSingularityVec π (ietOrbitSet π O.1)) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hsum O_idx
  let c₀ : ietSingularityOrbit π → ℝ := fun O ↦ if h : O = ⟦0⟧ then 0 else c ⟨O, h⟩
  let g : Fin (Fintype.card 𝒜 + 1) → ℝ := fun j ↦ c₀ ⟦j⟧
  have hre : ∀ j : Fin (Fintype.card 𝒜 + 1),
      (∑ O : {O : ietSingularityOrbit π // O ≠ ⟦0⟧},
        c O * if ⟦j⟧ = O.1 then (1 : ℝ) else 0) = g j := fun j ↦ by
    dsimp only [g]; rw [← sum_nonZeroOrbit_eq π c₀ (by simp [c₀]) j]
    refine Finset.sum_congr rfl fun O _ ↦ ?_; split_ifs <;> simp [c₀, O.2]
  have hstep : ∀ k : Fin (Fintype.card 𝒜), g (Fin.castSucc k) - g (Fin.succ k) = 0 := fun k ↦ by
    have hα := congrFun hsum (π.top.symm k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      ietSingularityVec_apply, mem_ietOrbitSet_iff, mul_sub, Finset.sum_sub_distrib, hre] at hα
    simpa using hα
  have hzero : ∀ n (hn : n ≤ Fintype.card 𝒜), g ⟨n, Nat.lt_succ_of_le hn⟩ = 0 := fun n hn ↦ by
    induction n with
    | zero => simp [g, c₀]
    | succ m ih =>
      have hs := hstep ⟨m, hn⟩
      rw [show Fin.castSucc (⟨m, hn⟩ : Fin _) = ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩
        from rfl, show Fin.succ (⟨m, hn⟩ : Fin _) = ⟨m + 1, Nat.lt_succ_of_le hn⟩ from rfl,
        ih (Nat.le_of_succ_le hn)] at hs; linarith
  obtain ⟨j, hj⟩ := Quotient.exists_rep O_idx.1
  have h1 : g j = 0 := by simpa using hzero (j : ℕ) (Nat.le_of_lt_succ j.isLt)
  have h2 : g j = c O_idx := by simp [g, c₀, hj, O_idx.2]
  exact h2 ▸ h1

/-- Exact kernel characterization: `v ∈ ker(Ω^π)` iff `v` lies in the span of `{λ(O) | O ≠ ⟦0⟧}`. -/
theorem mem_ker_ietIntersectionMatrix_iff (π : PermPair 𝒜) {v : 𝒜 → ℝ} :
    v ∈ LinearMap.ker ((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ)).mulVecLin ↔
      v ∈ Submodule.span ℝ (Set.range fun O : {O : ietSingularityOrbit π // O ≠ ⟦0⟧} ↦
        ietSingularityVec π (ietOrbitSet π O.1)) := by
  classical
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← ietTranslationVec_def] at hv
    let g : Fin (Fintype.card 𝒜 + 1) → ℝ := fun j ↦ - ∑ β with (π.top β : ℕ) < (j : ℕ), v β
    have hg0 : g 0 = 0 := by simp [g]
    have hgv : ∀ α : 𝒜, v α = g (Fin.castSucc (π.top α)) - g (Fin.succ (π.top α)) := fun α ↦ by
      have hflt : (Finset.univ.filter fun β : 𝒜 ↦ (π.top β : ℕ) < (π.top α : ℕ) + 1) =
          insert α (Finset.univ.filter fun β : 𝒜 ↦ (π.top β : ℕ) < (π.top α : ℕ)) := by
        ext β; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun h ↦ (lt_or_eq_of_le (Nat.lt_succ_iff.mp h)).elim Or.inr
          fun e ↦ Or.inl (π.top.injective (Fin.ext e)), fun h ↦ h.elim (fun e ↦ e ▸ by omega)
          fun _ ↦ by omega⟩
      simp only [g, Fin.val_castSucc, Fin.val_succ, hflt, Finset.sum_insert
        (by simp : α ∉ Finset.univ.filter fun β ↦ (π.top β : ℕ) < (π.top α : ℕ))]; ring
    have hg_sum : ∀ k : Fin (Fintype.card 𝒜),
        g (Fin.castSucc k) = - ∑ β with π.bot β < ietMonodromy π k, v β := fun k ↦ by
      have hα := congrFun hv (π.top.symm k)
      rw [ietTranslationVec_apply, Pi.zero_apply, sub_eq_zero, ietTopLeft_def, ietTopLeft_def,
        PermPair.swap_top, Equiv.apply_symm_apply] at hα
      simp only [g, Fin.val_castSucc, ← Fin.lt_def, ietMonodromy_apply]
      exact congrArg Neg.neg hα.symm
    have hg_σ : ∀ j : Fin (Fintype.card 𝒜 + 1), g (ietSingularityPerm π j) = g j := fun j ↦ by
      cases j using Fin.cases with
      | zero =>
        by_cases hc : 0 < Fintype.card 𝒜
        · have : Nonempty 𝒜 := Fintype.card_pos_iff.mp hc
          rw [ietSingularityPerm_zero, hg_sum, Equiv.apply_symm_apply, hg0]; simp
        · have : Subsingleton (Fin (Fintype.card 𝒜 + 1)) :=
            ⟨fun a b ↦ Fin.ext (by have := Nat.eq_zero_of_not_pos hc; omega)⟩
          rw [Subsingleton.elim (ietSingularityPerm π 0) 0]
      | succ k =>
        let α := π.top.symm k
        have hadd : - g (Fin.succ k) = ∑ β with π.bot β ≤ ietMonodromy π k, v β := by
          have h1 := hgv α; simp only [α, Equiv.apply_symm_apply] at h1; have h2 := hg_sum k
          have hflt : (Finset.univ.filter fun β : 𝒜 ↦ π.bot β ≤ ietMonodromy π k) =
              insert α (Finset.univ.filter fun β : 𝒜 ↦ π.bot β < ietMonodromy π k) := by
            ext β; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            exact ⟨fun h ↦ (lt_or_eq_of_le h).elim Or.inr fun e ↦ Or.inl (π.bot.injective e),
              fun h ↦ h.elim (fun e ↦ e ▸ le_rfl) le_of_lt⟩
          have hnot : α ∉ Finset.univ.filter fun β : 𝒜 ↦ π.bot β < ietMonodromy π k := by
            rw [Finset.mem_filter, not_and, ietMonodromy_apply]
            exact fun _ ↦ lt_irrefl _
          rw [hflt, Finset.sum_insert hnot]; linarith
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt (ietMonodromy π k).isLt) with hlt | heq
        · rw [ietSingularityPerm_succ_of_lt π hlt, hg_sum, Equiv.apply_symm_apply]
          have hflt : (Finset.univ.filter fun β : 𝒜 ↦
              π.bot β < ⟨(ietMonodromy π k : ℕ) + 1, hlt⟩) =
              Finset.univ.filter (fun β : 𝒜 ↦ π.bot β ≤ ietMonodromy π k) := by
            ext β; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
            omega
          rw [hflt]; linarith
        · rw [ietSingularityPerm_succ_of_last π heq]
          have hflt : (Finset.univ.filter fun β : 𝒜 ↦ π.bot β ≤ ietMonodromy π k) =
              Finset.univ := by
            ext β; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, iff_true]
            have := (π.bot β).isLt; omega
          have hflt2 : (Finset.univ.filter fun β : 𝒜 ↦ (π.top β : ℕ) < Fintype.card 𝒜) =
              Finset.univ := by ext β; simp
          rw [hflt] at hadd; simp only [g, Fin.val_last, hflt2]; linarith
    let c : ietSingularityOrbit π → ℝ := Quotient.lift g fun _ _ ↦ sameCycle_const hg_σ
    have hveq : v = ∑ O : {O : ietSingularityOrbit π // O ≠ ⟦0⟧},
        c O.1 • ietSingularityVec π (ietOrbitSet π O.1) := by
      ext α; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ietSingularityVec_apply,
        mem_ietOrbitSet_iff, mul_sub, Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin (Fintype.card 𝒜 + 1),
          (∑ O : {O : ietSingularityOrbit π // O ≠ ⟦0⟧},
            c O.1 * if ⟦j⟧ = O.1 then (1 : ℝ) else 0) = g j := fun j ↦ by
        change _ = c ⟦j⟧; rw [← sum_nonZeroOrbit_eq π c hg0 j]
        refine Finset.sum_congr rfl fun O _ ↦ ?_; split_ifs <;> ring
      rw [hterm, hterm, hgv α]
    rw [hveq]
    exact Submodule.sum_mem _ fun O _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨O, rfl⟩)
  · refine Submodule.span_induction (fun _ ⟨O, hO⟩ ↦ ?_) (by simp)
      (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun r _ _ ha ↦ Submodule.smul_mem _ r ha) hv
    rw [← hO, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact ietIntersectionMatrix_mulVec_orbit π O.1

/-- Dimension formula `dim(ker Ω^π) + 1 = κ` relating `ker(Ω^π)` to `#orbits`. -/
theorem finrank_ker_ietIntersectionMatrix_add_one (π : PermPair 𝒜) :
    Module.finrank ℝ
      (LinearMap.ker ((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ)).mulVecLin) + 1 =
      Fintype.card (ietSingularityOrbit π) := by
  classical
  have hker_eq : LinearMap.ker ((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ)).mulVecLin =
      Submodule.span ℝ (Set.range fun O : {O : ietSingularityOrbit π // O ≠ ⟦0⟧} ↦
        ietSingularityVec π (ietOrbitSet π O.1)) := by
    ext v; exact mem_ker_ietIntersectionMatrix_iff π
  rw [hker_eq, finrank_span_eq_card (linearIndependent_ietSingularityVec π)]
  have heq := Fintype.card_subtype_compl (fun O : ietSingularityOrbit π ↦ O = ⟦0⟧)
  rw [Fintype.card_subtype_eq] at heq; rw [heq]; exact Nat.sub_add_cancel Fintype.card_pos

end SingularityPermAndKernel

section BoundaryOperator

variable {𝒜 : Type*} [Fintype 𝒜]

/-- Endpoint bijection transporting left endpoints from `π` to `π.swap` via `ietMonodromy π`. -/
def ietSwapEndpointEquiv (π : PermPair 𝒜) : Equiv.Perm (Fin (Fintype.card 𝒜 + 1)) where
  toFun := Fin.lastCases (Fin.last (Fintype.card 𝒜)) fun k ↦ Fin.castSucc (ietMonodromy π k)
  invFun := Fin.lastCases (Fin.last (Fintype.card 𝒜)) fun k ↦
    Fin.castSucc ((ietMonodromy π).symm k)
  left_inv j := by
    cases j using Fin.lastCases with
    | last => dsimp only; rw [Fin.lastCases_last, Fin.lastCases_last]
    | cast k =>
      dsimp only; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, Equiv.symm_apply_apply]
  right_inv j := by
    cases j using Fin.lastCases with
    | last => dsimp only; rw [Fin.lastCases_last, Fin.lastCases_last]
    | cast k =>
      dsimp only; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, Equiv.apply_symm_apply]

lemma ietSwapEndpointEquiv_castSucc (π : PermPair 𝒜) (k : Fin (Fintype.card 𝒜)) :
    ietSwapEndpointEquiv π (Fin.castSucc k) = Fin.castSucc (ietMonodromy π k) := by
  dsimp only [ietSwapEndpointEquiv, Equiv.coe_fn_mk]; rw [Fin.lastCases_castSucc]

lemma ietSwapEndpointEquiv_last (π : PermPair 𝒜) :
    ietSwapEndpointEquiv π (Fin.last (Fintype.card 𝒜)) = Fin.last (Fintype.card 𝒜) := by
  dsimp only [ietSwapEndpointEquiv, Equiv.coe_fn_mk]; rw [Fin.lastCases_last]

private def permNegMap (π : PermPair 𝒜) : Fin (Fintype.card 𝒜 + 1) → Fin (Fintype.card 𝒜 + 1) :=
  Fin.cases 0 fun k ↦ Fin.succ (ietMonodromy π k)

private lemma ietSwapEndpointEquiv_singularityPerm (π : PermPair 𝒜)
    (j : Fin (Fintype.card 𝒜 + 1)) :
    ietSwapEndpointEquiv π (ietSingularityPerm π j) = permNegMap π j := by
  cases j using Fin.cases with
  | zero =>
    dsimp only [permNegMap]; rw [Fin.cases_zero]; by_cases hc : 0 < Fintype.card 𝒜
    · have : Nonempty 𝒜 := Fintype.card_pos_iff.mp hc
      rw [ietSingularityPerm_zero, ietSwapEndpointEquiv_castSucc, Equiv.apply_symm_apply]; rfl
    · have : Subsingleton (Fin (Fintype.card 𝒜 + 1)) :=
        ⟨fun a b ↦ Fin.ext (by have := Nat.eq_zero_of_not_pos hc; omega)⟩
      exact Subsingleton.elim _ _
  | succ k =>
    dsimp only [permNegMap]; rw [Fin.cases_succ]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt (ietMonodromy π k).isLt) with hlt | heq
    · rw [ietSingularityPerm_succ_of_lt π hlt, ietSwapEndpointEquiv_castSucc,
        Equiv.apply_symm_apply]; ext; simp
    · rw [ietSingularityPerm_succ_of_last π heq, ietSwapEndpointEquiv_last]; ext; exact heq.symm

lemma ietSwapEndpointEquiv_comp_singularityPerm (π : PermPair 𝒜)
    (j : Fin (Fintype.card 𝒜 + 1)) :
    ietSingularityPerm π.swap (ietSwapEndpointEquiv π (ietSingularityPerm π j)) =
      ietSwapEndpointEquiv π j := by
  rw [ietSwapEndpointEquiv_singularityPerm]; cases j using Fin.cases with
  | zero =>
    dsimp only [permNegMap]; rw [Fin.cases_zero]; by_cases hc : 0 < Fintype.card 𝒜
    · have : Nonempty 𝒜 := Fintype.card_pos_iff.mp hc
      rw [ietSingularityPerm_zero, ietMonodromy_swap]
      have hsym : ((ietMonodromy π)⁻¹).symm ⟨0, hc⟩ = ietMonodromy π ⟨0, hc⟩ := rfl
      rw [hsym, show (0 : Fin (Fintype.card 𝒜 + 1)) = Fin.castSucc ⟨0, hc⟩ from rfl,
        ietSwapEndpointEquiv_castSucc]
    · have : Subsingleton (Fin (Fintype.card 𝒜 + 1)) :=
        ⟨fun a b ↦ Fin.ext (by have := Nat.eq_zero_of_not_pos hc; omega)⟩
      exact Subsingleton.elim _ _
  | succ k =>
    dsimp only [permNegMap]; rw [Fin.cases_succ]
    have hinv : ietMonodromy π.swap (ietMonodromy π k) = k := by
      rw [ietMonodromy_swap]; exact (ietMonodromy π).symm_apply_apply k
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt k.isLt) with hlt | heq
    · have hk' : (ietMonodromy π.swap (ietMonodromy π k) : ℕ) + 1 < Fintype.card 𝒜 := by
        rw [hinv]; exact hlt
      rw [ietSingularityPerm_succ_of_lt π.swap hk',
        show Fin.succ k = Fin.castSucc ⟨(k : ℕ) + 1, hlt⟩ from Fin.ext rfl,
        ietSwapEndpointEquiv_castSucc]
      congr 1; apply (ietMonodromy π.swap).injective
      rw [Equiv.apply_symm_apply]; ext
      simp only [Fin.val_mk, ietMonodromy_swap, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    · have hk' : (ietMonodromy π.swap (ietMonodromy π k) : ℕ) + 1 = Fintype.card 𝒜 := by
        rw [hinv]; exact heq
      rw [ietSingularityPerm_succ_of_last π.swap hk',
        show Fin.succ k = Fin.last (Fintype.card 𝒜) from Fin.ext heq, ietSwapEndpointEquiv_last]

/-- Endpoint jump `∂φ(u_i)` with left-endpoint limits `φL` and right-endpoint limits `φR`. -/
def ietEndpointJump (π : PermPair 𝒜) (φL φR : 𝒜 → ℝ) (i : Fin (Fintype.card 𝒜 + 1)) : ℝ :=
  (if h : (i : ℕ) < Fintype.card 𝒜 then φL (π.top.symm ⟨i, h⟩) else 0) -
    (if h : 0 < (i : ℕ) then φR (π.top.symm ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩) else 0)

lemma ietEndpointJump_def (π : PermPair 𝒜) (φL φR : 𝒜 → ℝ) (i : Fin (Fintype.card 𝒜 + 1)) :
    ietEndpointJump π φL φR i =
      (if h : (i : ℕ) < Fintype.card 𝒜 then φL (π.top.symm ⟨i, h⟩) else 0) -
        (if h : 0 < (i : ℕ) then
          φR (π.top.symm ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩) else 0) := rfl

@[simp, grind =] lemma ietEndpointJump_zero [Nonempty 𝒜] (π : PermPair 𝒜) (φL φR : 𝒜 → ℝ) :
    ietEndpointJump π φL φR 0 = φL (π.top.symm ⟨0, Fintype.card_pos⟩) := by
  simp [ietEndpointJump_def, Fintype.card_pos]

@[simp, grind =] lemma ietEndpointJump_last [Nonempty 𝒜] (π : PermPair 𝒜) (φL φR : 𝒜 → ℝ) :
    ietEndpointJump π φL φR (Fin.last (Fintype.card 𝒜)) = - φR (topRightLabel π) := by
  simp [ietEndpointJump_def, Fintype.card_pos, topRightLabel_def]

lemma ietEndpointJump_interior (π : PermPair 𝒜) (φL φR : 𝒜 → ℝ) {i : Fin (Fintype.card 𝒜 + 1)}
    (hi0 : 0 < (i : ℕ)) (hid : (i : ℕ) < Fintype.card 𝒜) :
    ietEndpointJump π φL φR i =
      φL (π.top.symm ⟨i, hid⟩) - φR (π.top.symm ⟨(i : ℕ) - 1, by omega⟩) := by
  simp [ietEndpointJump_def, hi0, hid]

/-- Boundary operator `ℬ_O(φ) = ∑_{⟦i⟧ = O} ∂φ(u_i)` summing endpoint jumps over orbit `O`. -/
noncomputable def ietBoundaryOp (π : PermPair 𝒜) (φL φR : 𝒜 → ℝ)
    (O : ietSingularityOrbit π) : ℝ :=
  let := Classical.propDecidable
  ∑ i : Fin (Fintype.card 𝒜 + 1), if ⟦i⟧ = O then ietEndpointJump π φL φR i else 0

lemma ietBoundaryOp_def (π : PermPair 𝒜) (φL φR : 𝒜 → ℝ) (O : ietSingularityOrbit π) :
    ietBoundaryOp π φL φR O =
      (let := Classical.propDecidable
       ∑ i : Fin (Fintype.card 𝒜 + 1), if ⟦i⟧ = O then ietEndpointJump π φL φR i else 0) := rfl

lemma ietBoundaryOp_add (π : PermPair 𝒜) (φL₁ φR₁ φL₂ φR₂ : 𝒜 → ℝ) (O : ietSingularityOrbit π) :
    ietBoundaryOp π (φL₁ + φL₂) (φR₁ + φR₂) O =
      ietBoundaryOp π φL₁ φR₁ O + ietBoundaryOp π φL₂ φR₂ O := by
  classical
  simp only [ietBoundaryOp_def, ietEndpointJump_def, Pi.add_apply]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring

lemma ietBoundaryOp_neg (π : PermPair 𝒜) (φL φR : 𝒜 → ℝ) (O : ietSingularityOrbit π) :
    ietBoundaryOp π (-φL) (-φR) O = - ietBoundaryOp π φL φR O := by
  classical
  simp only [ietBoundaryOp_def, ietEndpointJump_def, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring

lemma ietBoundaryOp_sub (π : PermPair 𝒜) (φL₁ φR₁ φL₂ φR₂ : 𝒜 → ℝ) (O : ietSingularityOrbit π) :
    ietBoundaryOp π (φL₁ - φL₂) (φR₁ - φR₂) O =
      ietBoundaryOp π φL₁ φR₁ O - ietBoundaryOp π φL₂ φR₂ O := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ietBoundaryOp_add, ietBoundaryOp_neg]; rfl

private lemma ietBoundaryOp_eq_sum_branch (π : PermPair 𝒜) [DecidableEq (ietSingularityOrbit π)]
    (φL φR : 𝒜 → ℝ) (O : ietSingularityOrbit π) :
    ietBoundaryOp π φL φR O =
      ∑ α : 𝒜, ((if ⟦Fin.castSucc (π.top α)⟧ = O then φL α else 0) -
        (if ⟦Fin.succ (π.top α)⟧ = O then φR α else 0)) := by
  have hdef : ietBoundaryOp π φL φR O =
      ∑ i : Fin (Fintype.card 𝒜 + 1), if ⟦i⟧ = O then ietEndpointJump π φL φR i else 0 := by
    rw [ietBoundaryOp_def]; dsimp only
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl
  rw [hdef]
  have hL : (∑ i : Fin (Fintype.card 𝒜 + 1), if ⟦i⟧ = O then
      (if h : (i : ℕ) < Fintype.card 𝒜 then φL (π.top.symm ⟨i, h⟩) else 0) else 0) =
      ∑ α : 𝒜, if ⟦Fin.castSucc (π.top α)⟧ = O then φL α else 0 := by
    rw [Fin.sum_univ_castSucc, ← Equiv.sum_comp π.top.symm]; simp
  have hR : (∑ i : Fin (Fintype.card 𝒜 + 1), if ⟦i⟧ = O then
      (if h : 0 < (i : ℕ) then φR (π.top.symm ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩) else 0)
        else 0) =
      ∑ α : 𝒜, if ⟦Fin.succ (π.top α)⟧ = O then φR α else 0 := by
    rw [Fin.sum_univ_succ, ← Equiv.sum_comp π.top.symm]; simp
  rw [Finset.sum_sub_distrib, ← hL, ← hR, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [ietEndpointJump_def]; split_ifs <;> ring

/-- For an AIET with log-slope `ω : 𝒜 → ℝ`, `ℬ_O(ω) = ∑_α ω α * λ(O)_α`. -/
theorem ietBoundaryOp_aiet (π : PermPair 𝒜) (ω : 𝒜 → ℝ) (O : ietSingularityOrbit π) :
    ietBoundaryOp π ω ω O = ∑ α : 𝒜, ω α * ietSingularityVec π (ietOrbitSet π O) α := by
  classical
  rw [ietBoundaryOp_eq_sum_branch]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [ietSingularityVec_apply, mem_ietOrbitSet_iff]; split_ifs <;> ring

/-- Total boundary sum across all singularities equals `∑_α (φL α - φR α)`. -/
theorem sum_ietBoundaryOp (π : PermPair 𝒜) (φL φR : 𝒜 → ℝ) :
    ∑ O : ietSingularityOrbit π, ietBoundaryOp π φL φR O = ∑ α : 𝒜, (φL α - φR α) := by
  classical
  simp only [ietBoundaryOp_eq_sum_branch]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]; simp

/-- The sum of boundary values over all `σ`-orbits vanishes iff `∑_α (φR α - φL α) = 0`. -/
theorem sum_ietBoundaryOp_eq_zero_iff (π : PermPair 𝒜) (φL φR : 𝒜 → ℝ) :
    (∑ O : ietSingularityOrbit π, ietBoundaryOp π φL φR O = 0) ↔
      (∑ α : 𝒜, (φR α - φL α) = 0) := by
  rw [sum_ietBoundaryOp]
  have hneg : ∑ α : 𝒜, (φL α - φR α) = - ∑ α : 𝒜, (φR α - φL α) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hneg, neg_eq_zero]

/-- Coboundary vanishing (`C^1`-conjugacy invariance). -/
theorem ietBoundaryOp_coboundary_eq_zero (π : PermPair 𝒜)
    {ψTop ψBot : Fin (Fintype.card 𝒜 + 1) → ℝ} (h0 : ψTop 0 = ψBot 0)
    (hd : ψTop (Fin.last (Fintype.card 𝒜)) = ψBot (Fin.last (Fintype.card 𝒜)))
    (O : ietSingularityOrbit π) :
    ietBoundaryOp π
      (fun α ↦ ψBot (Fin.castSucc (π.bot α)) - ψTop (Fin.castSucc (π.top α)))
      (fun α ↦ ψBot (Fin.succ (π.bot α)) - ψTop (Fin.succ (π.top α))) O = 0 := by
  classical
  rw [ietBoundaryOp_def]
  have hjump : ∀ i : Fin (Fintype.card 𝒜 + 1),
      ietEndpointJump π
        (fun α ↦ ψBot (Fin.castSucc (π.bot α)) - ψTop (Fin.castSucc (π.top α)))
        (fun α ↦ ψBot (Fin.succ (π.bot α)) - ψTop (Fin.succ (π.top α))) i =
      ψBot (ietSwapEndpointEquiv π i) - ψBot (ietSwapEndpointEquiv π (ietSingularityPerm π i)) := by
    intro i; rw [ietSwapEndpointEquiv_singularityPerm]; cases i using Fin.cases with
    | zero =>
      dsimp only [permNegMap]; rw [Fin.cases_zero]; by_cases hc : 0 < Fintype.card 𝒜
      · have : Nonempty 𝒜 := Fintype.card_pos_iff.mp hc
        have heq0 : ietSwapEndpointEquiv π 0 = Fin.castSucc (ietMonodromy π ⟨0, hc⟩) :=
          ietSwapEndpointEquiv_castSucc π ⟨0, hc⟩
        rw [ietEndpointJump_zero, heq0, Equiv.apply_symm_apply]
        have hcast0 : Fin.castSucc (⟨0, hc⟩ : Fin (Fintype.card 𝒜)) = 0 := rfl
        rw [hcast0, h0]; rfl
      · have hc0 : Fintype.card 𝒜 = 0 := Nat.eq_zero_of_not_pos hc
        have : Subsingleton (Fin (Fintype.card 𝒜 + 1)) := ⟨fun a b ↦ Fin.ext (by omega)⟩
        rw [ietEndpointJump_def, Subsingleton.elim (ietSwapEndpointEquiv π 0) 0]; simp [hc0]
    | succ k =>
      dsimp only [permNegMap]; rw [Fin.cases_succ]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt k.isLt) with hlt | heq
      · have hsucc_eq : Fin.succ k = Fin.castSucc ⟨(k : ℕ) + 1, hlt⟩ := Fin.ext rfl
        have hk0 : (⟨((Fin.succ k : Fin _) : ℕ) - 1, by
            have := (Fin.succ k).isLt; omega⟩ : Fin (Fintype.card 𝒜)) = k := Fin.ext rfl
        have hk1 : (⟨((Fin.succ k : Fin _) : ℕ), by simpa using hlt⟩ : Fin (Fintype.card 𝒜)) =
            ⟨(k : ℕ) + 1, hlt⟩ := Fin.ext rfl
        rw [ietEndpointJump_interior _ _ _ (by simp) (by simpa using hlt), hk0, hk1, hsucc_eq,
          ietSwapEndpointEquiv_castSucc]
        simp only [ietMonodromy_apply, Equiv.apply_symm_apply, ← hsucc_eq]; ring
      · have hlast : Fin.succ k = Fin.last (Fintype.card 𝒜) := Fin.ext heq
        have : Nonempty 𝒜 := Fintype.card_pos_iff.mp (by omega)
        have htr : topRightLabel π = π.top.symm k := π.top.injective (Fin.ext (by
          rw [Equiv.apply_symm_apply, coe_top_topRightLabel]; omega))
        rw [hlast, ietEndpointJump_last, ietSwapEndpointEquiv_last, htr]
        simp only [ietMonodromy_apply, Equiv.apply_symm_apply, hlast]; rw [hd]; ring
  have hite : ∀ i : Fin (Fintype.card 𝒜 + 1),
      (if ⟦i⟧ = O then ψBot (ietSwapEndpointEquiv π i) -
        ψBot (ietSwapEndpointEquiv π (ietSingularityPerm π i)) else 0) =
      (if ⟦i⟧ = O then ψBot (ietSwapEndpointEquiv π i) else 0) -
      (if ⟦i⟧ = O then ψBot (ietSwapEndpointEquiv π (ietSingularityPerm π i)) else 0) :=
    fun i ↦ by split_ifs <;> ring
  simp_rw [hjump, hite, Finset.sum_sub_distrib]
  have hbij : (∑ i : Fin (Fintype.card 𝒜 + 1),
      if ⟦i⟧ = O then ψBot (ietSwapEndpointEquiv π (ietSingularityPerm π i)) else 0) =
      ∑ i : Fin (Fintype.card 𝒜 + 1), if ⟦i⟧ = O then ψBot (ietSwapEndpointEquiv π i) else 0 :=
    Fintype.sum_equiv (ietSingularityPerm π) _ _ fun i ↦ by
      rw [show (⟦ietSingularityPerm π i⟧ : ietSingularityOrbit π) = ⟦i⟧ from
        Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl)]
  rw [hbij, sub_self]

/-- Adding a `C^1`-conjugacy coboundary to `(φL, φR)` preserves `ietBoundaryOp π` on every orbit. -/
theorem ietBoundaryOp_c1_conjugate (π : PermPair 𝒜) (φL φR : 𝒜 → ℝ)
    {ψTop ψBot : Fin (Fintype.card 𝒜 + 1) → ℝ} (h0 : ψTop 0 = ψBot 0)
    (hd : ψTop (Fin.last (Fintype.card 𝒜)) = ψBot (Fin.last (Fintype.card 𝒜)))
    (O : ietSingularityOrbit π) :
    ietBoundaryOp π
      (fun α ↦ φL α + (ψBot (Fin.castSucc (π.bot α)) - ψTop (Fin.castSucc (π.top α))))
      (fun α ↦ φR α + (ψBot (Fin.succ (π.bot α)) - ψTop (Fin.succ (π.top α)))) O =
      ietBoundaryOp π φL φR O := by
  change ietBoundaryOp π
    (φL + fun α ↦ ψBot (Fin.castSucc (π.bot α)) - ψTop (Fin.castSucc (π.top α)))
    (φR + fun α ↦ ψBot (Fin.succ (π.bot α)) - ψTop (Fin.succ (π.top α))) O = _
  rw [ietBoundaryOp_add, ietBoundaryOp_coboundary_eq_zero π h0 hd O, add_zero]

lemma perm_conj_inv_sameCycle {α β : Type*} {τ₁ : Equiv.Perm α} {τ₂ : Equiv.Perm β}
    (e : α → β) (hconj : ∀ x, τ₂ (e (τ₁ x)) = e x) {x y : α} (h : τ₁.SameCycle x y) :
    τ₂.SameCycle (e x) (e y) := by
  have h1 : ∀ z, e (τ₁ z) = τ₂⁻¹ (e z) := fun z ↦ by
    apply τ₂.injective; change τ₂ (e (τ₁ z)) = τ₂ (τ₂.symm (e z))
    rw [Equiv.apply_symm_apply, hconj]
  have h2 : ∀ z, e (τ₁⁻¹ z) = τ₂ (e z) := fun z ↦ by
    change e (τ₁.symm z) = τ₂ (e z); rw [← hconj (τ₁.symm z), Equiv.apply_symm_apply]
  obtain ⟨n, rfl⟩ := h; refine ⟨-n, ?_⟩; induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [neg_add, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
      add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, h1, ih]
  | pred k ih =>
    have hL : τ₂ ^ (-(-(k : ℤ) - 1)) = τ₂ * τ₂ ^ (-(-(k : ℤ))) := by
      rw [show -(-(k : ℤ) - 1) = 1 + k by ring, zpow_add, zpow_one, neg_neg]
    have hR : τ₁ ^ (-(k : ℤ) - 1) = τ₁⁻¹ * τ₁ ^ (-(k : ℤ)) := by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]
    rw [hL, hR, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h2, ih]

/-- Canonical bijection between singularity orbits of `π` and `π.swap`. -/
def ietSwapOrbitEquiv (π : PermPair 𝒜) : ietSingularityOrbit π ≃ ietSingularityOrbit π.swap where
  toFun := Quotient.map (ietSwapEndpointEquiv π) fun _ _ ↦
    perm_conj_inv_sameCycle (ietSwapEndpointEquiv π) (ietSwapEndpointEquiv_comp_singularityPerm π)
  invFun := Quotient.map (ietSwapEndpointEquiv π).symm fun _ _ ↦
    perm_conj_inv_sameCycle (ietSwapEndpointEquiv π).symm fun z ↦ by
      apply (ietSwapEndpointEquiv π).injective; apply (ietSingularityPerm π.swap).injective
      rw [ietSwapEndpointEquiv_comp_singularityPerm π, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
  left_inv q := by induction q using Quotient.ind; simp
  right_inv q := by induction q using Quotient.ind; simp

/-- Swapping `π` negates `ietBoundaryOp` under `ietSwapOrbitEquiv` when `(φL, φR)` is negated. -/
theorem ietBoundaryOp_swap (π : PermPair 𝒜) (φL φR : 𝒜 → ℝ) (O : ietSingularityOrbit π) :
    ietBoundaryOp π.swap (-φL) (-φR) (ietSwapOrbitEquiv π O) = - ietBoundaryOp π φL φR O := by
  classical
  rw [ietBoundaryOp_eq_sum_branch, ietBoundaryOp_eq_sum_branch, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hq : ∀ x, (⟦ietSwapEndpointEquiv π x⟧ : ietSingularityOrbit π.swap) =
      ietSwapOrbitEquiv π ⟦x⟧ := fun _ ↦ rfl
  have hL : (⟦Fin.castSucc (π.swap.top α)⟧ = ietSwapOrbitEquiv π O) ↔
      (⟦Fin.castSucc (π.top α)⟧ = O) := by
    have hpos : Fin.castSucc (π.swap.top α) =
        ietSwapEndpointEquiv π (Fin.castSucc (π.top α)) := by
      rw [ietSwapEndpointEquiv_castSucc, ietMonodromy_apply, Equiv.symm_apply_apply]; rfl
    rw [hpos, hq, (ietSwapOrbitEquiv π).apply_eq_iff_eq]
  have hR : (⟦Fin.succ (π.swap.top α)⟧ = ietSwapOrbitEquiv π O) ↔
      (⟦Fin.succ (π.top α)⟧ = O) := by
    have hneg : Fin.succ (π.swap.top α) =
        ietSwapEndpointEquiv π (ietSingularityPerm π (Fin.succ (π.top α))) := by
      rw [ietSwapEndpointEquiv_singularityPerm]; dsimp only [permNegMap]
      rw [Fin.cases_succ, ietMonodromy_apply, Equiv.symm_apply_apply]; rfl
    rw [hneg, hq, (ietSwapOrbitEquiv π).apply_eq_iff_eq,
      show (⟦ietSingularityPerm π (Fin.succ (π.top α))⟧ : ietSingularityOrbit π) =
        ⟦Fin.succ (π.top α)⟧ from
        Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl)]
  simp only [Pi.neg_apply, hL, hR]; split_ifs <;> ring

private lemma rvZeroPerm_singularityPerm_eq [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) :
    let π' := rvZeroPerm π
    let b₁ : Fin (Fintype.card 𝒜 + 1) := Fin.succ (π.top (botRightLabel π))
    let b₀ : Fin (Fintype.card 𝒜 + 1) := Fin.castSucc (π.top (botRightLabel π))
    let e : Fin (Fintype.card 𝒜 + 1) := Fin.last (Fintype.card 𝒜)
    ietSingularityPerm π' e = b₀ ∧ ietSingularityPerm π b₁ = e ∧
    (if ietSingularityPerm π' b₁ = e then ietSingularityPerm π' (ietSingularityPerm π' b₁)
      else ietSingularityPerm π' b₁) = ietSingularityPerm π e ∧
    (∀ j, j ≠ b₁ → j ≠ e →
      (ietSingularityPerm π j = b₀ → ietSingularityPerm π' j = e) ∧
      (ietSingularityPerm π j ≠ b₀ → ietSingularityPerm π' j = ietSingularityPerm π j)) := by
  classical
  have hab := hπ.topRightLabel_ne_botRightLabel hm
  let k₀ : Fin (Fintype.card 𝒜) := π.bot (topRightLabel π)
  have hk₀_lt : (k₀ : ℕ) + 1 < Fintype.card 𝒜 := by
    have := bot_lt_card_sub_one_iff.mpr hab; omega
  have hp'_eq : ∀ k, ietMonodromy (rvZeroPerm π) k = rvCycle k₀ (ietMonodromy π k) := fun _ ↦ rfl
  have hp_top : ietMonodromy π (π.top (topRightLabel π)) = k₀ := by
    simp only [ietMonodromy_apply, Equiv.symm_apply_apply, k₀]
  have hp_bot : (ietMonodromy π (π.top (botRightLabel π)) : ℕ) = Fintype.card 𝒜 - 1 := by
    simp only [ietMonodromy_apply, Equiv.symm_apply_apply, coe_bot_botRightLabel]
  have he_top : Fin.last (Fintype.card 𝒜) = Fin.succ (π.top (topRightLabel π)) := by
    ext; simp only [Fin.val_last, Fin.val_succ, coe_top_topRightLabel]; omega
  have hsymm_eq : ∀ {a b : Fin (Fintype.card 𝒜)},
      a = rvCycle k₀ b →
        (ietMonodromy (rvZeroPerm π)).symm a = (ietMonodromy π).symm b := fun h ↦ by
    apply (ietMonodromy (rvZeroPerm π)).injective
    rw [Equiv.apply_symm_apply, hp'_eq, Equiv.apply_symm_apply, h]
  have hσ'e : ietSingularityPerm (rvZeroPerm π) (Fin.last (Fintype.card 𝒜)) =
      Fin.castSucc (π.top (botRightLabel π)) := by
    rw [he_top]
    have hlt' : (ietMonodromy (rvZeroPerm π) (π.top (topRightLabel π)) : ℕ) + 1 <
        Fintype.card 𝒜 := by
      rw [hp'_eq, hp_top, coe_rvCycle_of_le le_rfl]; exact hk₀_lt
    rw [ietSingularityPerm_succ_of_lt _ hlt']; congr 1
    rw [show π.top (botRightLabel π) =
      (ietMonodromy π).symm (ietMonodromy π (π.top (botRightLabel π)))
      from (Equiv.symm_apply_apply _ _).symm]
    apply hsymm_eq; ext
    simp only [coe_rvCycle_last hk₀_lt hp_bot, hp'_eq, hp_top, coe_rvCycle_of_le le_rfl]
  refine ⟨hσ'e, ietSingularityPerm_succ_of_last π (by rw [hp_bot]; omega), ?_, fun j hjb hje ↦ ?_⟩
  · by_cases hk_eq : (k₀ : ℕ) + 1 = Fintype.card 𝒜 - 1
    · have hp'_bot : (ietMonodromy (rvZeroPerm π) (π.top (botRightLabel π)) : ℕ) + 1 =
          Fintype.card 𝒜 := by rw [hp'_eq, coe_rvCycle_last hk₀_lt hp_bot]; omega
      have hσ'b₁ : ietSingularityPerm (rvZeroPerm π) (Fin.succ (π.top (botRightLabel π))) =
          Fin.last (Fintype.card 𝒜) := ietSingularityPerm_succ_of_last _ hp'_bot
      rw [ite_eq_left_iff.mpr fun h ↦ (h hσ'b₁).elim, hσ'b₁, hσ'e, he_top,
        ietSingularityPerm_succ_of_lt π (by rw [hp_top]; exact hk₀_lt)]
      congr 1; apply (ietMonodromy π).injective; rw [Equiv.apply_symm_apply]
      ext; simp only [hp_top, hp_bot, hk_eq]
    · have hp'_bot : (ietMonodromy (rvZeroPerm π) (π.top (botRightLabel π)) : ℕ) + 1 <
          Fintype.card 𝒜 := by rw [hp'_eq, coe_rvCycle_last hk₀_lt hp_bot]; omega
      have hσ'b₁ : ietSingularityPerm (rvZeroPerm π) (Fin.succ (π.top (botRightLabel π))) =
          Fin.castSucc ((ietMonodromy (rvZeroPerm π)).symm
            ⟨(ietMonodromy (rvZeroPerm π) (π.top (botRightLabel π)) : ℕ) + 1, hp'_bot⟩) :=
        ietSingularityPerm_succ_of_lt _ hp'_bot
      have hne : ietSingularityPerm (rvZeroPerm π) (Fin.succ (π.top (botRightLabel π))) ≠
          Fin.last (Fintype.card 𝒜) := by
        rw [hσ'b₁]; intro h; have := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at this; exact (Fin.isLt _).ne this
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, hσ'b₁, he_top,
        ietSingularityPerm_succ_of_lt π (by rw [hp_top]; exact hk₀_lt)]
      congr 1; apply hsymm_eq; ext
      rw [coe_rvCycle_of_gt_of_lt
        (by change (k₀ : ℕ) < (ietMonodromy π (π.top (topRightLabel π)) : ℕ) + 1
            rw [hp_top]; omega)
        (by change (ietMonodromy π (π.top (topRightLabel π)) : ℕ) + 1 + 1 < Fintype.card 𝒜
            rw [hp_top]; omega)]
      simp only [hp'_eq, coe_rvCycle_last hk₀_lt hp_bot, hp_top]
  · cases j using Fin.cases with
    | zero =>
      have hne0 : ietSingularityPerm π 0 ≠ Fin.castSucc (π.top (botRightLabel π)) := by
        intro heq; rw [ietSingularityPerm_zero] at heq
        have hinj : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card 𝒜)) =
            ietMonodromy π (π.top (botRightLabel π)) := by
          apply (ietMonodromy π).symm.injective; rw [Equiv.symm_apply_apply]
          exact Fin.castSucc_injective _ heq
        have h0 := congrArg Fin.val hinj; rw [hp_bot] at h0; simp only at h0; omega
      refine ⟨fun h ↦ (hne0 h).elim, fun _ ↦ ?_⟩
      rw [ietSingularityPerm_zero, ietSingularityPerm_zero,
        hsymm_eq (Fin.ext (coe_rvCycle_of_le (Nat.zero_le _)).symm)]
    | succ k =>
      have hk_ne_bot : k ≠ π.top (botRightLabel π) := fun h ↦ hjb (by rw [h])
      have hk_ne_top : k ≠ π.top (topRightLabel π) := fun h ↦ hje (by rw [h, he_top])
      have hpk_lt : (ietMonodromy π k : ℕ) + 1 < Fintype.card 𝒜 := by
        have h1 : (ietMonodromy π k : ℕ) ≠ (ietMonodromy π (π.top (botRightLabel π)) : ℕ) :=
          fun h ↦ hk_ne_bot ((ietMonodromy π).injective (Fin.ext h))
        have := (ietMonodromy π k).isLt; omega
      have hpk_ne_k₀ : (ietMonodromy π k : ℕ) ≠ (k₀ : ℕ) :=
        fun h ↦ hk_ne_top ((ietMonodromy π).injective
          (Fin.ext (h.trans (congrArg Fin.val hp_top).symm)))
      have hσ_val := ietSingularityPerm_succ_of_lt π hpk_lt
      by_cases hcond : (ietMonodromy π k : ℕ) + 1 = Fintype.card 𝒜 - 1
      · have hp'k : (ietMonodromy (rvZeroPerm π) k : ℕ) + 1 = Fintype.card 𝒜 := by
          rw [hp'_eq]; by_cases hle : (ietMonodromy π k : ℕ) ≤ k₀
          · omega
          · rw [coe_rvCycle_of_gt_of_lt (by omega) hpk_lt]; omega
        refine ⟨fun _ ↦ ietSingularityPerm_succ_of_last _ hp'k, fun hne ↦ (hne ?_).elim⟩
        rw [hσ_val]; congr 1; apply (ietMonodromy π).injective
        rw [Equiv.apply_symm_apply]; ext; simp only [hp_bot, hcond]
      · have hσ_ne : ietSingularityPerm π (Fin.succ k) ≠
            Fin.castSucc (π.top (botRightLabel π)) := by
          intro h; rw [hσ_val] at h
          have hinj : (⟨(ietMonodromy π k : ℕ) + 1, hpk_lt⟩ : Fin _) =
              ietMonodromy π (π.top (botRightLabel π)) := by
            apply (ietMonodromy π).symm.injective; rw [Equiv.symm_apply_apply]
            exact Fin.castSucc_injective _ h
          have hv := congrArg Fin.val hinj; rw [hp_bot] at hv; exact hcond hv
        have hp'k_lt : (ietMonodromy (rvZeroPerm π) k : ℕ) + 1 < Fintype.card 𝒜 := by
          rw [hp'_eq]; by_cases hle : (ietMonodromy π k : ℕ) ≤ k₀
          · rw [coe_rvCycle_of_le hle]; omega
          · rw [coe_rvCycle_of_gt_of_lt (by omega) hpk_lt]; omega
        refine ⟨fun h ↦ (hσ_ne h).elim, fun _ ↦ ?_⟩
        rw [ietSingularityPerm_succ_of_lt _ hp'k_lt, hσ_val]; congr 1; apply hsymm_eq; ext
        dsimp only
        by_cases hle : (ietMonodromy π k : ℕ) ≤ k₀
        · rw [coe_rvCycle_of_le (show (⟨(ietMonodromy π k : ℕ) + 1, hpk_lt⟩ : Fin _).1 ≤ k₀ by
            change (ietMonodromy π k : ℕ) + 1 ≤ k₀; omega), hp'_eq, coe_rvCycle_of_le hle]
        · rw [coe_rvCycle_of_gt_of_lt (by change (k₀ : ℕ) < _ + 1; omega)
            (by change _ + 1 + 1 < _; omega), hp'_eq, coe_rvCycle_of_gt_of_lt (by omega) hpk_lt]

private lemma sameCycle_skip_eq_iff {α : Type*} [Finite α] [DecidableEq α]
    (τ : Equiv.Perm α) (e : α) {x y : α} (hxe : x ≠ e) (hye : y ≠ e) :
    τ.SameCycle x y ↔ ∃ n : ℕ, (fun z ↦ if τ z = e then τ (τ z) else τ z)^[n] x = y := by
  let step := fun z ↦ if τ z = e then τ (τ z) else τ z
  have hstep_ne : ∀ z ≠ e, step z ≠ e := fun z hze ↦ by
    dsimp only [step]; split_ifs with hz
    · exact fun h ↦ hze ((τ.injective (h.trans hz.symm)).symm.trans hz)
    · exact hz
  refine ⟨fun hsc ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hsc.exists_nat_pow_eq; rw [Equiv.Perm.coe_pow] at hm
    have hreach : ∀ k : ℕ, ∀ z, z ≠ e → τ^[k] z ≠ e → ∃ n : ℕ, step^[n] z = τ^[k] z := by
      intro k; induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro z hze hr; cases k with
        | zero => exact ⟨0, rfl⟩
        | succ r =>
          by_cases h1 : τ z = e
          · cases r with
            | zero => exact (hr h1).elim
            | succ s =>
              have hst : step z = τ^[2] z := by
                dsimp only [step]; rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim]; rfl
              have hs_eq : τ^[s + 2] z = τ^[s] (step z) := by
                rw [hst, ← Function.iterate_add_apply]
              rw [hs_eq] at hr ⊢
              obtain ⟨n, hn⟩ := ih s (by omega) (step z) (hstep_ne z hze) hr
              exact ⟨n + 1, by rw [Function.iterate_succ_apply, hn]⟩
          · obtain ⟨n, hn⟩ := ih r (by omega) (τ z) h1 (by rwa [← Function.iterate_succ_apply])
            exact ⟨n + 1, by
              rw [Function.iterate_succ_apply,
                show step z = τ z from ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, hn,
                ← Function.iterate_succ_apply]⟩
    obtain ⟨n, hn⟩ := hreach m x hxe (hm ▸ hye); exact ⟨n, hn.trans hm⟩
  · have hind : ∀ n z, τ.SameCycle z (step^[n] z) := fun n ↦ by
      induction n with
      | zero => intro _; exact Equiv.Perm.SameCycle.rfl
      | succ k ih =>
        intro z; rw [Function.iterate_succ_apply']; refine (ih z).trans ?_
        dsimp only [step]; split_ifs
        · exact Equiv.Perm.sameCycle_apply_right.mpr
            (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl)
        · exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
    exact hn ▸ hind n x

/-- The singularity permutation `σ` sends `Fin.succ (π.top (botRightLabel π))` to `Fin.last |𝒜|`. -/
lemma ietSingularityPerm_botRightLabel_succ [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) :
    ietSingularityPerm π (Fin.succ (π.top (botRightLabel π))) = Fin.last (Fintype.card 𝒜) :=
  (rvZeroPerm_singularityPerm_eq hπ hm).2.1

/-- Under Type-0 Rauzy–Veech induction, `σ'` sends `Fin.last |𝒜|` to
`Fin.castSucc (π.top (botRightLabel π))`. -/
lemma ietSingularityPerm_rvZeroPerm_last [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) :
    ietSingularityPerm (rvZeroPerm π) (Fin.last (Fintype.card 𝒜)) =
      Fin.castSucc (π.top (botRightLabel π)) :=
  (rvZeroPerm_singularityPerm_eq hπ hm).1

/-- Type-0 Rauzy–Veech induction preserves the `σ`-orbit relation on `{0, ..., |𝒜| - 1}`. -/
lemma rvZeroPerm_sameCycle_iff_of_lt [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) (i j : Fin (Fintype.card 𝒜)) :
    (ietSingularityPerm (rvZeroPerm π)).SameCycle (Fin.castSucc i) (Fin.castSucc j) ↔
      (ietSingularityPerm π).SameCycle (Fin.castSucc i) (Fin.castSucc j) := by
  let σ := ietSingularityPerm π; let σ' := ietSingularityPerm (rvZeroPerm π)
  let e : Fin (Fintype.card 𝒜 + 1) := Fin.last (Fintype.card 𝒜)
  let b₀ : Fin (Fintype.card 𝒜 + 1) := Fin.castSucc (π.top (botRightLabel π))
  let b₁ : Fin (Fintype.card 𝒜 + 1) := Fin.succ (π.top (botRightLabel π))
  obtain ⟨hσ'e, hσb₁, hσ'b₁_ret, hrest⟩ := rvZeroPerm_singularityPerm_eq hπ hm
  have hb₀e : b₀ ≠ e := fun h ↦ (Fin.isLt (π.top (botRightLabel π))).ne (congrArg Fin.val h)
  have hret_eq : ∀ x : Fin (Fintype.card 𝒜 + 1), x ≠ e →
      (if σ' x = e then σ' (σ' x) else σ' x) = (if σ x = e then σ (σ x) else σ x) := fun x hxe ↦ by
    by_cases hxb₁ : x = b₁
    · subst hxb₁; rw [ite_eq_left_iff.mpr fun h ↦ (h hσb₁).elim, hσb₁]; exact hσ'b₁_ret
    · obtain ⟨h1, h2⟩ := hrest x hxb₁ hxe
      by_cases hxb₀ : σ x = b₀
      · rw [ite_eq_left_iff.mpr fun h ↦ (h (h1 hxb₀)).elim, h1 hxb₀, hσ'e, hxb₀,
          ite_eq_right_iff.mpr fun h ↦ (hb₀e h).elim]
      · have hσx_ne : σ x ≠ e := fun h ↦ hxb₁ (σ.injective (h.trans hσb₁.symm))
        rw [ite_eq_right_iff.mpr fun h ↦ (hσx_ne ((h2 hxb₀) ▸ h)).elim,
          ite_eq_right_iff.mpr fun h ↦ (hσx_ne h).elim, h2 hxb₀]
  have hi_ne : Fin.castSucc i ≠ e := fun h ↦ (Fin.isLt i).ne (congrArg Fin.val h)
  have hj_ne : Fin.castSucc j ≠ e := fun h ↦ (Fin.isLt j).ne (congrArg Fin.val h)
  rw [sameCycle_skip_eq_iff σ' e hi_ne hj_ne, sameCycle_skip_eq_iff σ e hi_ne hj_ne]
  have hiter : ∀ n z, z ≠ e →
      (fun u ↦ if σ' u = e then σ' (σ' u) else σ' u)^[n] z =
      (fun u ↦ if σ u = e then σ (σ u) else σ u)^[n] z := fun n ↦ by
    induction n with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro z hze; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hret_eq z hze]
      exact ih _ (by
        split_ifs with h
        · exact fun heq ↦ hze ((σ.injective (h.trans heq.symm)).trans h)
        · exact h)
  simp_rw [hiter _ _ hi_ne]

/-- Canonical bijection `ietSingularityOrbit π ≃ ietSingularityOrbit (rvZeroPerm π)`. -/
def rvZeroOrbitEquiv [Nonempty 𝒜] {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) :
    ietSingularityOrbit π ≃ ietSingularityOrbit (rvZeroPerm π) :=
  let hb₁ : (π.top (botRightLabel π) : ℕ) + 1 < Fintype.card 𝒜 := by
    have hne := hπ.topRightLabel_ne_botRightLabel hm
    have hkt : (π.top (topRightLabel π) : ℕ) = Fintype.card 𝒜 - 1 := coe_top_topRightLabel π
    have hne_val : (π.top (botRightLabel π) : ℕ) ≠ Fintype.card 𝒜 - 1 :=
      fun h ↦ hne (π.top.injective (Fin.ext (hkt.trans h.symm)))
    have := (π.top (botRightLabel π)).isLt; omega
  let proj : Fin (Fintype.card 𝒜 + 1) → Fin (Fintype.card 𝒜) :=
    Fin.lastCases ⟨(π.top (botRightLabel π) : ℕ) + 1, hb₁⟩ id
  let proj' : Fin (Fintype.card 𝒜 + 1) → Fin (Fintype.card 𝒜) :=
    Fin.lastCases (π.top (botRightLabel π)) id
  have hproj_sc : ∀ x : Fin (Fintype.card 𝒜 + 1),
      (ietSingularityPerm π).SameCycle x (Fin.castSucc (proj x)) := fun x ↦ by
    cases x using Fin.lastCases with
    | last =>
      dsimp only [proj]; rw [Fin.lastCases_last]
      have hcast : Fin.castSucc (⟨(π.top (botRightLabel π) : ℕ) + 1, hb₁⟩ : Fin _) =
          Fin.succ (π.top (botRightLabel π)) := Fin.ext rfl
      rw [hcast, ← ietSingularityPerm_botRightLabel_succ hπ hm]
      exact Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl
    | cast k =>
      dsimp only [proj]; rw [Fin.lastCases_castSucc]; exact Equiv.Perm.SameCycle.rfl
  have hproj'_sc : ∀ x : Fin (Fintype.card 𝒜 + 1),
      (ietSingularityPerm (rvZeroPerm π)).SameCycle x (Fin.castSucc (proj' x)) := fun x ↦ by
    cases x using Fin.lastCases with
    | last =>
      dsimp only [proj']; rw [Fin.lastCases_last]
      rw [← ietSingularityPerm_rvZeroPerm_last hπ hm]
      exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
    | cast k =>
      dsimp only [proj']; rw [Fin.lastCases_castSucc]; exact Equiv.Perm.SameCycle.rfl
  { toFun := Quotient.lift (fun x ↦ ⟦Fin.castSucc (proj x)⟧) fun x y hxy ↦
      Quotient.sound <| (rvZeroPerm_sameCycle_iff_of_lt hπ hm _ _).mpr <|
        (hproj_sc x).symm.trans (hxy.trans (hproj_sc y))
    invFun := Quotient.lift (fun x ↦ ⟦Fin.castSucc (proj' x)⟧) fun x y hxy ↦
      Quotient.sound <| (rvZeroPerm_sameCycle_iff_of_lt hπ hm _ _).mp <|
        (hproj'_sc x).symm.trans (hxy.trans (hproj'_sc y))
    left_inv := fun O ↦ by
      induction O using Quotient.ind with
      | _ x =>
        rw [Quotient.lift_mk, Quotient.lift_mk]
        dsimp only [proj']; rw [Fin.lastCases_castSucc, id_eq]
        exact Quotient.sound (hproj_sc x).symm
    right_inv := fun O' ↦ by
      induction O' using Quotient.ind with
      | _ x =>
        rw [Quotient.lift_mk, Quotient.lift_mk]
        dsimp only [proj]; rw [Fin.lastCases_castSucc, id_eq]
        exact Quotient.sound (hproj'_sc x).symm }

lemma rvZeroOrbitEquiv_castSucc [Nonempty 𝒜] {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (k : Fin (Fintype.card 𝒜)) :
    rvZeroOrbitEquiv hπ hm ⟦Fin.castSucc k⟧ = ⟦Fin.castSucc k⟧ := by
  dsimp only [rvZeroOrbitEquiv, Equiv.coe_fn_mk]
  rw [Quotient.lift_mk, Fin.lastCases_castSucc]; rfl

/-- Type-0 Rauzy–Veech log-derivative left-endpoint update. -/
noncomputable def rvZeroLogDL [Nonempty 𝒜] (π : PermPair 𝒜) (φL : 𝒜 → ℝ) (c : ℝ) (α : 𝒜) : ℝ :=
  let := Classical.propDecidable
  if α = botRightLabel π then φL α + c else φL α

lemma rvZeroLogDL_def [Nonempty 𝒜] (π : PermPair 𝒜) (φL : 𝒜 → ℝ) (c : ℝ) (α : 𝒜) :
    rvZeroLogDL π φL c α =
      (let := Classical.propDecidable
       if α = botRightLabel π then φL α + c else φL α) := rfl

/-- Type-0 Rauzy–Veech log-derivative right-endpoint update. -/
noncomputable def rvZeroLogDR [Nonempty 𝒜] (π : PermPair 𝒜) (φR : 𝒜 → ℝ) (c : ℝ) (α : 𝒜) : ℝ :=
  let := Classical.propDecidable
  if α = topRightLabel π then c
  else if α = botRightLabel π then φR α + φR (topRightLabel π) else φR α

lemma rvZeroLogDR_def [Nonempty 𝒜] (π : PermPair 𝒜) (φR : 𝒜 → ℝ) (c : ℝ) (α : 𝒜) :
    rvZeroLogDR π φR c α =
      (let := Classical.propDecidable
       if α = topRightLabel π then c
       else if α = botRightLabel π then φR α + φR (topRightLabel π) else φR α) := rfl

/-- Type-0 Rauzy–Veech invariance of `ietBoundaryOp` for a `C^1` GIET with cut-point
log-derivative `c`. -/
theorem ietBoundaryOp_rvZeroPerm [Nonempty 𝒜] {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (φL φR : 𝒜 → ℝ) (c : ℝ) (O : ietSingularityOrbit π) :
    ietBoundaryOp (rvZeroPerm π) (rvZeroLogDL π φL c) (rvZeroLogDR π φR c)
      (rvZeroOrbitEquiv hπ hm O) = ietBoundaryOp π φL φR O := by
  classical
  have hab := hπ.topRightLabel_ne_botRightLabel hm
  obtain ⟨hσ'e, hσb₁, _⟩ := rvZeroPerm_singularityPerm_eq hπ hm
  let α_t := topRightLabel π; let α_b := botRightLabel π
  let b₀ : Fin (Fintype.card 𝒜 + 1) := Fin.castSucc (π.top α_b)
  let b₁ : Fin (Fintype.card 𝒜 + 1) := Fin.succ (π.top α_b)
  let e : Fin (Fintype.card 𝒜 + 1) := Fin.last (Fintype.card 𝒜)
  have hcast_eq : ∀ k : Fin (Fintype.card 𝒜),
      (⟦Fin.castSucc k⟧ = rvZeroOrbitEquiv hπ hm O) ↔ (⟦Fin.castSucc k⟧ = O) := fun k ↦ by
    rw [← rvZeroOrbitEquiv_castSucc hπ hm k]; exact (rvZeroOrbitEquiv hπ hm).apply_eq_iff_eq
  have hsucc_eq : ∀ k : Fin (Fintype.card 𝒜), k ≠ π.top α_t →
      ((⟦Fin.succ k⟧ = rvZeroOrbitEquiv hπ hm O) ↔ (⟦Fin.succ k⟧ = O)) := fun k hk ↦ by
    have hk1 : (k : ℕ) + 1 < Fintype.card 𝒜 := by
      have hkt : (π.top (topRightLabel π) : ℕ) = Fintype.card 𝒜 - 1 := coe_top_topRightLabel π
      have hkne : (k : ℕ) ≠ Fintype.card 𝒜 - 1 := fun h ↦ hk (Fin.ext (h.trans hkt.symm))
      have := k.isLt; omega
    rw [show Fin.succ k = Fin.castSucc ⟨(k : ℕ) + 1, hk1⟩ from Fin.ext rfl, hcast_eq]
  have he_π : (⟦e⟧ = O) ↔ (⟦b₁⟧ = O) := by
    rw [show (⟦e⟧ : ietSingularityOrbit π) = ⟦b₁⟧ from by
      dsimp only [e, b₁, α_b]; rw [← hσb₁]
      exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl)]
  have he_π' : (⟦e⟧ = rvZeroOrbitEquiv hπ hm O) ↔ (⟦b₀⟧ = O) := by
    rw [show (⟦e⟧ : ietSingularityOrbit (rvZeroPerm π)) = ⟦b₀⟧ from by
      dsimp only [e, b₀, α_b]; rw [← hσ'e]
      exact Quotient.sound (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl),
      hcast_eq]
  rw [ietBoundaryOp_eq_sum_branch, ietBoundaryOp_eq_sum_branch]
  have hsplit : ∀ f : 𝒜 → ℝ,
      ∑ α : 𝒜, f α = f α_t + f α_b + ∑ α ∈ (Finset.univ.erase α_t).erase α_b, f α := fun f ↦ by
    have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ α_t)
    have h2 := Finset.add_sum_erase (Finset.univ.erase α_t) f
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩)
    linarith
  rw [hsplit, hsplit]
  have hrest_sum : ∑ α ∈ (Finset.univ.erase α_t).erase α_b,
      ((if ⟦Fin.castSucc ((rvZeroPerm π).top α)⟧ = rvZeroOrbitEquiv hπ hm O then
          rvZeroLogDL π φL c α else 0) -
        (if ⟦Fin.succ ((rvZeroPerm π).top α)⟧ = rvZeroOrbitEquiv hπ hm O then
          rvZeroLogDR π φR c α else 0)) =
      ∑ α ∈ (Finset.univ.erase α_t).erase α_b,
      ((if ⟦Fin.castSucc (π.top α)⟧ = O then φL α else 0) -
        (if ⟦Fin.succ (π.top α)⟧ = O then φR α else 0)) := by
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hα; rw [rvZeroPerm_top]
    simp only [hcast_eq, hsucc_eq _ fun h ↦ hα.2.1 (π.top.injective h),
      rvZeroLogDL_def, rvZeroLogDR_def]
    rw [ite_eq_right_iff.mpr fun h ↦ (hα.1 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hα.2.1 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hα.1 h).elim]
  rw [hrest_sum, add_left_inj]
  have ht_succ : Fin.succ (π.top α_t) = e := by
    ext; simp only [α_t, e, Fin.val_succ, Fin.val_last, coe_top_topRightLabel]; omega
  rw [rvZeroPerm_top]
  simp only [hcast_eq, hsucc_eq (π.top α_b) (fun h ↦ hab (π.top.injective h).symm),
    ht_succ, he_π, he_π', rvZeroLogDL_def, rvZeroLogDR_def]
  change ((if ⟦Fin.castSucc (π.top α_t)⟧ = O then _ else 0) -
      (if ⟦b₀⟧ = O then _ else 0)) +
    ((if ⟦b₀⟧ = O then _ else 0) - (if ⟦b₁⟧ = O then _ else 0)) =
    ((if ⟦Fin.castSucc (π.top α_t)⟧ = O then _ else 0) - (if ⟦b₁⟧ = O then _ else 0)) +
    ((if ⟦b₀⟧ = O then _ else 0) - (if ⟦b₁⟧ = O then _ else 0))
  dsimp only [α_t, α_b]
  rw [ite_eq_right_iff.mpr fun h ↦ (hab h).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, ite_eq_right_iff.mpr fun h ↦ (hab.symm h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  by_cases h1 : ⟦Fin.castSucc (π.top (topRightLabel π))⟧ = O <;>
    by_cases h2 : ⟦b₁⟧ = O <;> by_cases h3 : ⟦b₀⟧ = O <;>
    simp only [h1, h2, h3, ↓reduceIte] <;> ring

private lemma ietBoundaryOp_rvOnePerm [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) (φL φR : 𝒜 → ℝ) (c : ℝ) :
    ∃ e : ietSingularityOrbit π ≃ ietSingularityOrbit (rvZeroPerm π.swap).swap,
      ∀ O : ietSingularityOrbit π,
        ietBoundaryOp (rvZeroPerm π.swap).swap (rvZeroLogDL π.swap φL c)
          (rvZeroLogDR π.swap φR c) (e O) = ietBoundaryOp π φL φR O := by
  classical
  refine ⟨(ietSwapOrbitEquiv π).trans ((rvZeroOrbitEquiv hπ.swap hm).trans
    (ietSwapOrbitEquiv (rvZeroPerm π.swap))), fun O ↦ ?_⟩
  dsimp only [Equiv.trans_apply]
  have hsw := ietBoundaryOp_rvZeroPerm hπ.swap hm (-φL) (-φR) (-c) (ietSwapOrbitEquiv π O)
  have hsw2 := ietBoundaryOp_swap (rvZeroPerm π.swap)
    (rvZeroLogDL π.swap (-φL) (-c)) (rvZeroLogDR π.swap (-φR) (-c))
    (rvZeroOrbitEquiv hπ.swap hm (ietSwapOrbitEquiv π O))
  rw [ietBoundaryOp_swap π φL φR O] at hsw
  have hnegL : -rvZeroLogDL π.swap (-φL) (-c) = rvZeroLogDL π.swap φL c := by
    ext α; simp only [rvZeroLogDL_def, Pi.neg_apply]; split_ifs <;> ring
  have hnegR : -rvZeroLogDR π.swap (-φR) (-c) = rvZeroLogDR π.swap φR c := by
    ext α; simp only [rvZeroLogDR_def, Pi.neg_apply]; split_ifs <;> ring
  rw [hnegL, hnegR] at hsw2; linarith

/-- Full Type-0 / Type-1 Rauzy–Veech invariance of `ietBoundaryOp` for `C^1` GIETs with
cut-point log-derivative `c`. -/
theorem ietBoundaryOp_rauzyVeech [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) (u w : 𝒜 → ℝ)
    (φL φR : 𝒜 → ℝ) (c : ℝ) :
    let := Classical.propDecidable
    let π' := if w (botRightLabel π) < u (topRightLabel π) then rvZeroPerm π
      else (rvZeroPerm π.swap).swap
    let φL' := if w (botRightLabel π) < u (topRightLabel π) then rvZeroLogDL π φL c
      else rvZeroLogDL π.swap φL c
    let φR' := if w (botRightLabel π) < u (topRightLabel π) then rvZeroLogDR π φR c
      else rvZeroLogDR π.swap φR c
    ∃ e : ietSingularityOrbit π ≃ ietSingularityOrbit π',
      ∀ O : ietSingularityOrbit π, ietBoundaryOp π' φL' φR' (e O) = ietBoundaryOp π φL φR O := by
  dsimp only
  cases Classical.propDecidable (w (botRightLabel π) < u (topRightLabel π)) with
  | isTrue _ =>
    exact ⟨rvZeroOrbitEquiv hπ hm, fun O ↦ ietBoundaryOp_rvZeroPerm hπ hm φL φR c O⟩
  | isFalse _ =>
    exact ietBoundaryOp_rvOnePerm hπ hm φL φR c

/-- Kernel subspace `K_π = ker(Ω^π)` inside `EuclideanSpace ℝ 𝒜`. -/
noncomputable def ietKernelSubspace (π : PermPair 𝒜) : Submodule ℝ (EuclideanSpace ℝ 𝒜) :=
  LinearMap.ker (((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ)).mulVecLin.comp
    (EuclideanSpace.equiv 𝒜 ℝ).toLinearMap)

lemma ietKernelSubspace_def (π : PermPair 𝒜) :
    ietKernelSubspace π =
      LinearMap.ker (((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ)).mulVecLin.comp
        (EuclideanSpace.equiv 𝒜 ℝ).toLinearMap) := rfl

@[simp, grind =] lemma mem_ietKernelSubspace_iff {π : PermPair 𝒜} {v : EuclideanSpace ℝ 𝒜} :
    v ∈ ietKernelSubspace π ↔
      (ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) *ᵥ v.ofLp = 0 := Iff.rfl

/-- Orthogonal characterization for AIETs (`prop: boundary_AIETs`). -/
theorem ietBoundaryOp_eq_iff_starProjection_eq (π : PermPair 𝒜) (ω₁ ω₂ : 𝒜 → ℝ) :
    ietBoundaryOp π ω₁ ω₁ = ietBoundaryOp π ω₂ ω₂ ↔
      (ietKernelSubspace π).starProjection (WithLp.toLp 2 ω₁) =
        (ietKernelSubspace π).starProjection (WithLp.toLp 2 ω₂) := by
  have hsub : ∀ O : ietSingularityOrbit π,
      ietBoundaryOp π ω₁ ω₁ O - ietBoundaryOp π ω₂ ω₂ O =
        ⟪WithLp.toLp 2 (ietSingularityVec π (ietOrbitSet π O)),
          WithLp.toLp 2 (ω₁ - ω₂)⟫_ℝ := fun O ↦ by
    rw [← ietBoundaryOp_sub, ietBoundaryOp_aiet, EuclideanSpace.inner_toLp_toLp, dotProduct]
    exact Finset.sum_congr rfl fun α _ ↦ by simp [star_trivial]
  have hspan : ∀ v : EuclideanSpace ℝ 𝒜, v ∈ ietKernelSubspace π ↔
      v ∈ Submodule.span ℝ (Set.range fun O : {O : ietSingularityOrbit π // O ≠ ⟦0⟧} ↦
        WithLp.toLp 2 (ietSingularityVec π (ietOrbitSet π O.1))) := fun v ↦ by
    rw [mem_ietKernelSubspace_iff]
    change v.ofLp ∈ LinearMap.ker ((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ)).mulVecLin ↔ _
    rw [mem_ker_ietIntersectionMatrix_iff]
    let e := (WithLp.linearEquiv 2 ℝ (𝒜 → ℝ)).symm
    have hmap : Submodule.span ℝ (Set.range fun O : {O : ietSingularityOrbit π // O ≠ ⟦0⟧} ↦
        WithLp.toLp 2 (ietSingularityVec π (ietOrbitSet π O.1))) =
        Submodule.map e.toLinearMap (Submodule.span ℝ
          (Set.range fun O : {O : ietSingularityOrbit π // O ≠ ⟦0⟧} ↦
            ietSingularityVec π (ietOrbitSet π O.1))) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [hmap, Submodule.mem_map_equiv]; rfl
  have horth : (∀ O : ietSingularityOrbit π,
      ⟪WithLp.toLp 2 (ietSingularityVec π (ietOrbitSet π O)), WithLp.toLp 2 (ω₁ - ω₂)⟫_ℝ = 0) ↔
      WithLp.toLp 2 (ω₁ - ω₂) ∈ (ietKernelSubspace π)ᗮ := by
    refine ⟨fun h v hv ↦ ?_, fun h O ↦
      h _ ((mem_ietKernelSubspace_iff).mpr (ietIntersectionMatrix_mulVec_orbit π O))⟩
    rw [hspan] at hv
    exact Submodule.span_induction (fun _ ⟨O, hO⟩ ↦ hO ▸ h O.1) (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hv
  have hfun : ietBoundaryOp π ω₁ ω₁ = ietBoundaryOp π ω₂ ω₂ ↔
      ∀ O : ietSingularityOrbit π, ietBoundaryOp π ω₁ ω₁ O - ietBoundaryOp π ω₂ ω₂ O = 0 := by
    simp only [funext_iff, sub_eq_zero]
  rw [hfun]; simp_rw [hsub]
  rw [horth, ← (ietKernelSubspace π).starProjection_apply_eq_zero_iff,
    show WithLp.toLp 2 (ω₁ - ω₂) = WithLp.toLp 2 ω₁ - WithLp.toLp 2 ω₂ from rfl,
    map_sub, sub_eq_zero]

end BoundaryOperator

section Witnesses

private def finThreeRevPerm : PermPair (Fin 3) where
  top := Equiv.refl (Fin 3)
  bot := Equiv.swap (0 : Fin 3) 2

private lemma isIrreducible_finThreeRevPerm : IsIrreduciblePermPair finThreeRevPerm := by
  rw [isIrreduciblePermPair_iff]; intro k hk1 hk3 heq
  have h0 := Set.ext_iff.mp heq 0
  rcases (by change k < 3 at hk3; omega : k = 1 ∨ k = 2) with rfl | rfl <;>
    exact absurd h0 (by decide)

/-- Nontrivial `Fin 3` witness for singularity orbits, `ker Ω^π`, and `starProjection`. -/
theorem exists_fin_three_singularity_boundary_and_starProjection_witness :
    ∃ (π : PermPair (Fin 3)) (O : ietSingularityOrbit π) (ω₁ ω₂ ω₃ : Fin 3 → ℝ),
      IsIrreduciblePermPair π ∧
      Fintype.card (ietSingularityOrbit π) = 2 ∧
      Module.finrank ℝ
        (LinearMap.ker ((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ)).mulVecLin) = 1 ∧
      ietSingularityVec π (ietOrbitSet π O) ≠ 0 ∧
      (ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ) *ᵥ
        ietSingularityVec π (ietOrbitSet π O) = 0 ∧
      ω₁ ≠ ω₂ ∧
      ietBoundaryOp π ω₁ ω₁ = ietBoundaryOp π ω₂ ω₂ ∧
      (ietKernelSubspace π).starProjection (WithLp.toLp 2 ω₁) =
        (ietKernelSubspace π).starProjection (WithLp.toLp 2 ω₂) ∧
      ietBoundaryOp π ω₁ ω₁ ≠ ietBoundaryOp π ω₃ ω₃ := by
  classical
  let π := finThreeRevPerm
  have hσ0 : ietSingularityPerm finThreeRevPerm 0 = 2 := by decide
  have hσ1 : ietSingularityPerm finThreeRevPerm 1 = 3 := by decide
  have hσ2 : ietSingularityPerm finThreeRevPerm 2 = 0 := by decide
  have hσ3 : ietSingularityPerm finThreeRevPerm 3 = 1 := by decide
  have hq02 : (⟦0⟧ : ietSingularityOrbit π) = ⟦2⟧ := Quotient.sound <| by
    rw [show (2 : Fin (Fintype.card (Fin 3) + 1)) = ietSingularityPerm finThreeRevPerm 0 from
      hσ0.symm]
    exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
  have hq13 : (⟦1⟧ : ietSingularityOrbit π) = ⟦3⟧ := Quotient.sound <| by
    rw [show (3 : Fin (Fintype.card (Fin 3) + 1)) = ietSingularityPerm finThreeRevPerm 1 from
      hσ1.symm]
    exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
  let cls : Fin 4 → Bool := fun j ↦ (j == 1) || (j == 3)
  have hcls : ∀ x : Fin 4, cls (ietSingularityPerm π x) = cls x := fun x ↦ by
    fin_cases x
    · change cls (ietSingularityPerm finThreeRevPerm 0) = cls 0; rw [hσ0]; rfl
    · change cls (ietSingularityPerm finThreeRevPerm 1) = cls 1; rw [hσ1]; rfl
    · change cls (ietSingularityPerm finThreeRevPerm 2) = cls 2; rw [hσ2]; rfl
    · change cls (ietSingularityPerm finThreeRevPerm 3) = cls 3; rw [hσ3]; rfl
  have hq01_ne : (⟦0⟧ : ietSingularityOrbit π) ≠ ⟦1⟧ := fun h ↦ by
    have := sameCycle_const hcls (Quotient.exact h); simp [cls] at this
  let orbEquiv : ietSingularityOrbit π ≃ Bool :=
    { toFun := Quotient.lift cls fun _ _ ↦ sameCycle_const hcls
      invFun := fun b ↦ if b then ⟦1⟧ else ⟦0⟧
      left_inv := fun q ↦ by
        induction q using Quotient.ind with
        | _ j =>
          fin_cases j
          · rfl
          · rfl
          · change (⟦0⟧ : ietSingularityOrbit π) = ⟦2⟧; exact hq02
          · change (⟦1⟧ : ietSingularityOrbit π) = ⟦3⟧; exact hq13
      right_inv := fun b ↦ by cases b <;> rfl }
  have hcard : Fintype.card (ietSingularityOrbit π) = 2 := by
    rw [Fintype.card_congr orbEquiv, Fintype.card_bool]
  have hdim : Module.finrank ℝ
      (LinearMap.ker ((ietIntersectionMatrix π).map (Int.cast : ℤ → ℝ)).mulVecLin) = 1 := by
    have := finrank_ker_ietIntersectionMatrix_add_one π; omega
  let O : ietSingularityOrbit π := ⟦1⟧
  have hvec_ne : ietSingularityVec π (ietOrbitSet π O) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    have h0_ne : Fin.castSucc (π.top 0) ∉ ietOrbitSet π O := hq01_ne
    have h1_mem : Fin.succ (π.top 0) ∈ ietOrbitSet π O := rfl
    simp only [ietSingularityVec_apply, h0_ne, h1_mem, ↓reduceIte] at h0; norm_num at h0
  let ω₁ : Fin 3 → ℝ := ![1, 2, 0]
  let ω₂ : Fin 3 → ℝ := ![2, 3, 0]
  let ω₃ : Fin 3 → ℝ := ![2, 2, 0]
  have horb : ∀ q : ietSingularityOrbit π, q = ⟦0⟧ ∨ q = O := fun q ↦ by
    induction q using Quotient.ind with
    | _ j =>
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl hq02.symm
      · exact Or.inr hq13.symm
  have hmem0 : ∀ j : Fin 4, j ∈ ietOrbitSet π ⟦0⟧ ↔ cls j = false := fun j ↦ by
    change (⟦j⟧ : ietSingularityOrbit π) = ⟦0⟧ ↔ _; rw [← orbEquiv.apply_eq_iff_eq]; rfl
  have hmem1 : ∀ j : Fin 4, j ∈ ietOrbitSet π O ↔ cls j = true := fun j ↦ by
    change (⟦j⟧ : ietSingularityOrbit π) = O ↔ _; rw [← orbEquiv.apply_eq_iff_eq]; rfl
  have hvec0 : ietSingularityVec π (ietOrbitSet π ⟦0⟧) = ![1, -1, 1] := by
    ext α; rw [ietSingularityVec_apply]
    change (if ((α : Fin 3)).castSucc ∈ ietOrbitSet π ⟦0⟧ then (1 : ℝ) else 0) -
      (if ((α : Fin 3)).succ ∈ ietOrbitSet π ⟦0⟧ then 1 else 0) = _
    simp only [hmem0]; fin_cases α <;> norm_num [cls]
  have hvec1 : ietSingularityVec π (ietOrbitSet π O) = ![-1, 1, -1] := by
    ext α; rw [ietSingularityVec_apply]
    change (if ((α : Fin 3)).castSucc ∈ ietOrbitSet π O then (1 : ℝ) else 0) -
      (if ((α : Fin 3)).succ ∈ ietOrbitSet π O then 1 else 0) = _
    simp only [hmem1]; fin_cases α <;> norm_num [cls]
  have hbeq : ietBoundaryOp π ω₁ ω₁ = ietBoundaryOp π ω₂ ω₂ := by
    ext q; rcases horb q with rfl | rfl <;>
      simp only [ietBoundaryOp_aiet, hvec0, hvec1, Fin.sum_univ_three, ω₁, ω₂,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] <;> norm_num
  have hbne : ietBoundaryOp π ω₁ ω₁ ≠ ietBoundaryOp π ω₃ ω₃ := fun h ↦ by
    have hO := congrFun h O
    simp only [ietBoundaryOp_aiet, hvec1, Fin.sum_univ_three, ω₁, ω₃,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at hO
    norm_num at hO
  exact ⟨π, O, ω₁, ω₂, ω₃, isIrreducible_finThreeRevPerm, hcard, hdim, hvec_ne,
    ietIntersectionMatrix_mulVec_orbit π O,
    fun h ↦ by have := congrFun h 0; simp [ω₁, ω₂] at this, hbeq,
    (ietBoundaryOp_eq_iff_starProjection_eq π ω₁ ω₂).mp hbeq, hbne⟩

end Witnesses

end Dynamics
