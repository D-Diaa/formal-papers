module

public import PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.Hyperideal

import Mathlib.Order.Zorn

/-!
# Maximal $\mathbf{C}$-Hyperideals, Jacobson and Prime Radicals, and 2-Absorbing Primary Theory

This module develops the theory of maximal $\mathbf{C}$-hyperideals, local multiplicative
hyperrings, Jacobson radicals, prime $\mathbf{C}$-hyperideals, the $\mathbf{C}$-prime radical,
quasi-primary hyperideals, and 2-absorbing / 2-absorbing primary $\mathbf{C}$-hyperideals on top
of `PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.Hyperideal`:

1. **Maximal $\mathbf{C}$-hyperideals and Jacobson radicals**: `IsMaximalC`, `IsLocalC`,
   `jacobson` ($J(R)$), relative Jacobson radical `jacobsonOf` ($J(I)$), the characterization of
   $\mathbf{C}$-local hyperrings via maximality of $J(R)$, and Krull's maximal
   $\mathbf{C}$-hyperideal existence theorem (`exists_le_isMaximalC`).
2. **Prime $\mathbf{C}$-hyperideals and the $\mathbf{C}$-prime radical**: `IsPrimeC`,
   `cPrimeRadical`, basic lattice and intersection properties (`cPrimeRadical_inf`), maximal
   implies prime (`IsMaximalC.isPrimeC`), Dasgupta's elementwise hyperpower characterization
   (`mem_cPrimeRadical_iff_exists_hmulPowSucc`), and coincidence with `primeRadical` on
   $\mathbf{C}$-hyperideals (`cPrimeRadical_eq_primeRadical_of_isCHyperideal`).
3. **Quasi-primary and 2-absorbing primary $\mathbf{C}$-hyperideals**: `IsQuasiPrimary`,
   `IsTwoAbsorbing`, `IsTwoAbsorbingPrimary`, and Anbarloei's radical theorem
   (`IsTwoAbsorbingPrimary.isTwoAbsorbing_cPrimeRadical`): the $\mathbf{C}$-prime radical of any
   2-absorbing primary $\mathbf{C}$-hyperideal is 2-absorbing.

## Main definitions

- `PaperLib.Hyperring.Hyperideal.IsMaximalC`, `PaperLib.Hyperring.Hyperideal.IsLocalC`,
  `PaperLib.Hyperring.Hyperideal.jacobson`, `PaperLib.Hyperring.Hyperideal.jacobsonOf`:
  maximal $\mathbf{C}$-hyperideals, $\mathbf{C}$-local hyperrings, and Jacobson radicals.
- `PaperLib.Hyperring.Hyperideal.IsPrimeC`, `PaperLib.Hyperring.Hyperideal.cPrimeRadical`:
  prime $\mathbf{C}$-hyperideals and the $\mathbf{C}$-prime radical.
- `PaperLib.Hyperring.Hyperideal.IsQuasiPrimary`,
  `PaperLib.Hyperring.Hyperideal.IsTwoAbsorbing`,
  `PaperLib.Hyperring.Hyperideal.IsTwoAbsorbingPrimary`:
  quasi-primary, 2-absorbing, and 2-absorbing primary $\mathbf{C}$-hyperideals.

## Main results

- `PaperLib.Hyperring.Hyperideal.isLocalC_iff_jacobson_isMaximalC`: a multiplicative hyperring is
  $\mathbf{C}$-local if and only if its Jacobson radical is a maximal $\mathbf{C}$-hyperideal.
- `PaperLib.Hyperring.Hyperideal.exists_le_isMaximalC`: Krull's maximal $\mathbf{C}$-hyperideal
  existence theorem.
- `PaperLib.Hyperring.Hyperideal.IsMaximalC.isPrimeC`: every maximal $\mathbf{C}$-hyperideal in a
  commutative multiplicative hyperring with weak identity is a prime $\mathbf{C}$-hyperideal.
- `PaperLib.Hyperring.Hyperideal.mem_cPrimeRadical_iff_exists_hmulPowSucc`,
  `PaperLib.Hyperring.Hyperideal.cPrimeRadical_eq_primeRadical_of_isCHyperideal`:
  Dasgupta's hyperpower characterization of `cPrimeRadical` and its equality with `primeRadical`
  on $\mathbf{C}$-hyperideals.
- `PaperLib.Hyperring.Hyperideal.IsTwoAbsorbingPrimary.isTwoAbsorbing_cPrimeRadical`:
  the $\mathbf{C}$-prime radical of any 2-absorbing primary $\mathbf{C}$-hyperideal is 2-absorbing.

## References

- R. Rota, *Strongly distributive multiplicative hyperrings*, J. Geom. **39** (1990), 130–138,
  `doi:10.1007/bf01222145`.
- U. Dasgupta, *On prime and primary hyperideals of a multiplicative hyperring*,
  An. Ştiinţ. Univ. Al. I. Cuza Iaşi. Mat. (N.S.) **58** (2012), no. 1, 19–37,
  `doi:10.2478/v10157-011-0039-7`.
- M. Anbarloei, *2-absorbing and 2-absorbing primary hyperideals of a multiplicative hyperring*,
  Matematiche (Catania) **72** (2017), no. 1, 105–121.
-/

public section

namespace PaperLib.Hyperring.Hyperideal

open scoped Pointwise

/-! ### Section 1: Maximal $\mathbf{C}$-Hyperideals, Local Hyperrings, and Jacobson Radicals -/

section GeneralMaximalAndJacobson
variable {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R]

/-- A $\mathbf{C}$-hyperideal `M` is maximal if it is proper and no $\mathbf{C}$-hyperideal
properly contains `M` other than `⊤`. -/
@[expose] def IsMaximalC (M : Hyperideal R) : Prop :=
  M ≠ ⊤ ∧ M.IsCHyperideal ∧ ∀ I : Hyperideal R, I.IsCHyperideal → M < I → I = ⊤

variable (R) in
/-- A multiplicative hyperring is $\mathbf{C}$-local if it has a unique maximal
$\mathbf{C}$-hyperideal. -/
@[expose] def IsLocalC : Prop :=
  ∃! M : Hyperideal R, M.IsMaximalC

variable (R) in
/-- The Jacobson radical `J(R)`: intersection of all maximal $\mathbf{C}$-hyperideals of `R`. -/
@[expose] def jacobson : Hyperideal R :=
  sInf {M : Hyperideal R | M.IsMaximalC}

/-- `jacobson R` is always a $\mathbf{C}$-hyperideal. -/
lemma isCHyperideal_jacobson : (jacobson R).IsCHyperideal :=
  isCHyperideal_sInf fun _ hM ↦ hM.2.1

/-- `jacobson R` is contained in every maximal $\mathbf{C}$-hyperideal. -/
lemma jacobson_le_of_isMaximalC {M : Hyperideal R} (hM : M.IsMaximalC) : jacobson R ≤ M :=
  fun _ hx ↦ mem_sInf.mp hx M hM

/-- Whenever at least one maximal $\mathbf{C}$-hyperideal exists, `jacobson R` is proper. -/
lemma isProper_jacobson (hM : ∃ M : Hyperideal R, M.IsMaximalC) : (jacobson R).IsProper := by
  rcases hM with ⟨M, hM⟩
  intro htop
  have hle : (⊤ : Hyperideal R) ≤ M := htop ▸ jacobson_le_of_isMaximalC hM
  exact hM.1 (le_antisymm le_top hle)

/-- `IsLocalC R` holds iff `jacobson R` is a maximal $\mathbf{C}$-hyperideal. -/
theorem isLocalC_iff_jacobson_isMaximalC : IsLocalC R ↔ (jacobson R).IsMaximalC := by
  constructor
  · rintro ⟨M, hM, huniq⟩
    have heq : jacobson R = M := by
      apply le_antisymm (jacobson_le_of_isMaximalC hM)
      intro x hx
      refine mem_sInf.mpr fun N hN ↦ ?_
      rw [huniq N hN]
      exact hx
    rwa [heq]
  · intro hJ
    refine ⟨jacobson R, hJ, fun M hM ↦ ?_⟩
    by_contra hne
    have hlt : jacobson R < M := lt_of_le_of_ne (jacobson_le_of_isMaximalC hM) (Ne.symm hne)
    exact hM.1 (hJ.2.2 M hM.2.1 hlt)

/-- Relative Jacobson radical `J(I)`: intersection of all maximal $\mathbf{C}$-hyperideals of `R`
containing `I`. -/
@[expose] def jacobsonOf (I : Hyperideal R) : Hyperideal R :=
  sInf {M : Hyperideal R | M.IsMaximalC ∧ I ≤ M}

/-- `jacobsonOf I` is always a $\mathbf{C}$-hyperideal. -/
lemma isCHyperideal_jacobsonOf (I : Hyperideal R) : (jacobsonOf I).IsCHyperideal :=
  isCHyperideal_sInf fun _ hM ↦ hM.1.2.1

/-- `I ≤ jacobsonOf I`. -/
lemma le_jacobsonOf (I : Hyperideal R) : I ≤ jacobsonOf I := fun _ hx ↦
  mem_sInf.mpr fun _ hM ↦ hM.2 hx

/-- `jacobson R ≤ jacobsonOf I`. -/
lemma jacobson_le_jacobsonOf (I : Hyperideal R) : jacobson R ≤ jacobsonOf I := fun _ hx ↦
  mem_sInf.mpr fun M hM ↦ mem_sInf.mp hx M hM.1

/-- When `I ≤ jacobson R`, `jacobsonOf I = jacobson R`. -/
lemma jacobsonOf_eq_jacobson_of_le {I : Hyperideal R} (h : I ≤ jacobson R) :
    jacobsonOf I = jacobson R := by
  apply le_antisymm _ (jacobson_le_jacobsonOf I)
  intro x hx
  refine mem_sInf.mpr fun M hM ↦ ?_
  exact mem_sInf.mp hx M ⟨hM, h.trans (jacobson_le_of_isMaximalC hM)⟩

/-- Krull's maximal $\mathbf{C}$-hyperideal existence theorem: every proper
$\mathbf{C}$-hyperideal in a multiplicative hyperring with weak identity is contained in a
maximal $\mathbf{C}$-hyperideal. -/
theorem exists_le_isMaximalC [One R] [IsHyperringIdentity R] {I : Hyperideal R}
    (hIC : I.IsCHyperideal) (hIp : I.IsProper) :
    ∃ M : Hyperideal R, M.IsMaximalC ∧ I ≤ M := by
  let S : Set (Hyperideal R) := {K : Hyperideal R | K.IsCHyperideal ∧ I ≤ K ∧ K.IsProper}
  have hI_mem : I ∈ S := ⟨hIC, le_rfl, hIp⟩
  obtain ⟨M, hIM, hMmax⟩ := zorn_le_nonempty₀ S (fun c hcS hchain y hyc ↦ by
    have _ : Nonempty c := ⟨⟨y, hyc⟩⟩
    have hdir : ∀ i j : c, ∃ k : c, i.1 ≤ k.1 ∧ j.1 ≤ k.1 := fun i j ↦
      (hchain.total i.2 j.2).elim (fun hij ↦ ⟨j, hij, le_rfl⟩) (fun hji ↦ ⟨i, le_rfl, hji⟩)
    let U := directedUnion (fun i : c ↦ i.1) hdir
    have hUp : U.IsProper := by
      rw [isProper_iff_one_not_mem]
      intro h1U
      rcases mem_directedUnion.mp h1U with ⟨⟨K, hK⟩, h1K⟩
      exact (isProper_iff_one_not_mem.mp (hcS hK).2.2) h1K
    refine ⟨U, ⟨isCHyperideal_directedUnion hdir fun i ↦ (hcS i.2).1,
        fun _ hz ↦ mem_directedUnion.mpr ⟨⟨y, hyc⟩, (hcS hyc).2.1 hz⟩, hUp⟩,
      fun K hK _ hz ↦ mem_directedUnion.mpr ⟨⟨K, hK⟩, hz⟩⟩) I hI_mem
  have hM_mem := hMmax.prop
  refine ⟨M, ⟨hM_mem.2.2, hM_mem.1, fun J hJC hMJ ↦ ?_⟩, hIM⟩
  by_contra hJp
  exact hMmax.not_gt ⟨hJC, hM_mem.2.1.trans hMJ.le, hJp⟩ hMJ

end GeneralMaximalAndJacobson

/-! ### Section 2: Prime $\mathbf{C}$-Hyperideals and the $\mathbf{C}$-Prime Radical -/

section GeneralPrimeAndRadical
variable {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R]

/-- A $\mathbf{C}$-hyperideal `P` is prime if it is proper and `x ∘ y ⊆ P → x ∈ P ∨ y ∈ P`. -/
@[expose] def IsPrimeC (P : Hyperideal R) : Prop :=
  P.IsProper ∧ P.IsCHyperideal ∧
    ∀ x y : R, HyperMul.hmul x y ⊆ (P : Set R) → x ∈ P ∨ y ∈ P

/-- Every prime $\mathbf{C}$-hyperideal is a prime hyperideal. -/
lemma IsPrimeC.isPrimeHyperideal {P : Hyperideal R} (hP : P.IsPrimeC) : P.IsPrimeHyperideal :=
  ⟨hP.1, hP.2.2⟩

/-- In a prime $\mathbf{C}$-hyperideal `P`, `x^(n+1) ⊆ P ↔ x ∈ P`. -/
lemma IsPrimeC.hmulPowSucc_subset_iff {P : Hyperideal R} (hP : P.IsPrimeC) (x : R) (n : ℕ) :
    hmulPowSucc x n ⊆ (P : Set R) ↔ x ∈ P := by
  constructor
  · induction n with
    | zero => intro h; exact h (Set.mem_singleton x)
    | succ n ih =>
      intro h
      rw [MultiplicativeHyperring.hmulPowSucc_succ_left, ← hmulSet_singleton_left] at h
      by_cases hx : x ∈ P
      · exact hx
      · apply ih
        intro y hy
        have hxy : HyperMul.hmul x y ⊆ (P : Set R) :=
          (subset_hmulSet_of_mem (Set.mem_singleton x) hy).trans h
        exact (hP.2.2 x y hxy).resolve_left hx
  · intro hx; exact P.hmulPowSucc_subset_of_mem hx n

/-- The $\mathbf{C}$-prime radical `cPrimeRadical I`: intersection of all prime
$\mathbf{C}$-hyperideals containing `I`. -/
@[expose] def cPrimeRadical (I : Hyperideal R) : Hyperideal R :=
  sInf {P : Hyperideal R | P.IsPrimeC ∧ I ≤ P}

/-- `cPrimeRadical I` is always a $\mathbf{C}$-hyperideal. -/
lemma isCHyperideal_cPrimeRadical (I : Hyperideal R) : (cPrimeRadical I).IsCHyperideal :=
  isCHyperideal_sInf fun _ hP ↦ hP.1.2.1

/-- `I ≤ cPrimeRadical I`. -/
lemma le_cPrimeRadical (I : Hyperideal R) : I ≤ cPrimeRadical I := fun _ hx ↦
  mem_sInf.mpr fun _ hP ↦ hP.2 hx

/-- Monotonicity of `cPrimeRadical`. -/
lemma cPrimeRadical_mono {I J : Hyperideal R} (h : I ≤ J) :
    cPrimeRadical I ≤ cPrimeRadical J := fun _ hx ↦
  mem_sInf.mpr fun P hP ↦ mem_sInf.mp hx P ⟨hP.1, h.trans hP.2⟩

/-- If `P` is a prime $\mathbf{C}$-hyperideal and `I ≤ P`, then `cPrimeRadical I ≤ P`. -/
lemma cPrimeRadical_le_of_isPrimeC {I P : Hyperideal R} (hP : P.IsPrimeC) (hIP : I ≤ P) :
    cPrimeRadical I ≤ P := fun _ hx ↦
  mem_sInf.mp hx P ⟨hP, hIP⟩

/-- `cPrimeRadical P = P` for every prime $\mathbf{C}$-hyperideal `P`. -/
@[simp] lemma cPrimeRadical_eq_self_of_isPrimeC {P : Hyperideal R} (hP : P.IsPrimeC) :
    cPrimeRadical P = P :=
  le_antisymm (cPrimeRadical_le_of_isPrimeC hP le_rfl) (le_cPrimeRadical P)

/-- Idempotence `cPrimeRadical (cPrimeRadical I) = cPrimeRadical I`. -/
@[simp] lemma cPrimeRadical_cPrimeRadical (I : Hyperideal R) :
    cPrimeRadical (cPrimeRadical I) = cPrimeRadical I := by
  apply le_antisymm _ (le_cPrimeRadical _)
  intro x hx
  refine mem_sInf.mpr fun P hP ↦ ?_
  exact mem_sInf.mp hx P ⟨hP.1, cPrimeRadical_le_of_isPrimeC hP.1 hP.2⟩

/-- `cPrimeRadical (I ⊓ J) = cPrimeRadical I ⊓ cPrimeRadical J` for any hyperideals `I` and `J`. -/
theorem cPrimeRadical_inf (I J : Hyperideal R) :
    cPrimeRadical (I ⊓ J) = cPrimeRadical I ⊓ cPrimeRadical J := by
  apply le_antisymm (le_inf (cPrimeRadical_mono inf_le_left) (cPrimeRadical_mono inf_le_right))
  intro x hx
  refine mem_sInf.mpr fun P hP ↦ ?_
  rcases hP with ⟨hP, hIJP⟩
  by_cases hIP : I ≤ P
  · exact mem_sInf.mp hx.1 P ⟨hP, hIP⟩
  · have hJP : J ≤ P := by
      intro b hb
      rcases Set.not_subset.mp hIP with ⟨a, haI, haP⟩
      have hab : HyperMul.hmul a b ⊆ (P : Set R) :=
        (Set.subset_inter (I.hmul_subset_right haI b) (J.hmul_subset_left a hb)).trans hIJP
      exact (hP.2.2 a b hab).resolve_left haP
    exact mem_sInf.mp hx.2 P ⟨hP, hJP⟩

end GeneralPrimeAndRadical

section CommPrimeAndRadical
variable {R : Type*} [AddCommGroup R] [CommMultiplicativeHyperring R]

/-- Every maximal $\mathbf{C}$-hyperideal in a commutative multiplicative hyperring with weak
identity is a prime $\mathbf{C}$-hyperideal. -/
theorem IsMaximalC.isPrimeC [One R] [IsHyperringIdentity R] {M : Hyperideal R}
    (hM : M.IsMaximalC) : M.IsPrimeC := by
  refine ⟨hM.1, hM.2.1, fun x y hxy ↦ ?_⟩
  by_cases hy : y ∈ M
  · exact Or.inr hy
  · have hxC : x ∈ M.colonElem y := mem_colonElem_iff.mpr hxy
    by_cases heq : M = M.colonElem y
    · exact Or.inl (heq ▸ hxC)
    · exfalso
      have htop : M.colonElem y = ⊤ :=
        hM.2.2 (M.colonElem y) (isCHyperideal_colonElem hM.2.1 y)
          (lt_of_le_of_ne (M.le_colonElem y) heq)
      have h1 : (1 : R) ∈ M.colonElem y := by rw [htop]; exact mem_top 1
      exact hy (mem_colonElem_iff.mp h1 (IsHyperringIdentity.one_mem_hmul y))

/-- `cPrimeRadical (jacobson R) = jacobson R` in any commutative multiplicative hyperring with weak
identity. -/
@[simp] lemma cPrimeRadical_jacobson [One R] [IsHyperringIdentity R] :
    cPrimeRadical (jacobson R) = jacobson R := by
  apply le_antisymm _ (le_cPrimeRadical _)
  intro x hx
  refine mem_sInf.mpr fun M hM ↦ ?_
  exact mem_sInf.mp hx M ⟨hM.isPrimeC, jacobson_le_of_isMaximalC hM⟩

/-- If `I ≤ jacobson R`, then `cPrimeRadical I ≤ jacobson R`. -/
lemma cPrimeRadical_le_jacobson_of_le [One R] [IsHyperringIdentity R] {I : Hyperideal R}
    (h : I ≤ jacobson R) : cPrimeRadical I ≤ jacobson R :=
  (cPrimeRadical_mono h).trans_eq cPrimeRadical_jacobson

/-- Dasgupta's radical theorem for `cPrimeRadical`: for any $\mathbf{C}$-hyperideal `I` in a
commutative multiplicative hyperring, `x ∈ cPrimeRadical I ↔ ∃ n : ℕ, hmulPowSucc x n ⊆ I`. -/
theorem mem_cPrimeRadical_iff_exists_hmulPowSucc {I : Hyperideal R} (hI : I.IsCHyperideal)
    {x : R} : x ∈ cPrimeRadical I ↔ ∃ n : ℕ, hmulPowSucc x n ⊆ (I : Set R) := by
  constructor
  · intro hx
    by_contra hno
    push Not at hno
    let S : Set (Hyperideal R) :=
      {K : Hyperideal R | K.IsCHyperideal ∧ I ≤ K ∧ ∀ n : ℕ, ¬(hmulPowSucc x n ⊆ (K : Set R))}
    have hI_mem : I ∈ S := ⟨hI, le_rfl, hno⟩
    obtain ⟨P, _, hPmax⟩ := zorn_le_nonempty₀ S (fun c hcS hchain y hyc ↦ by
      have _ : Nonempty c := ⟨⟨y, hyc⟩⟩
      have hdir : ∀ i j : c, ∃ k : c, i.1 ≤ k.1 ∧ j.1 ≤ k.1 := fun i j ↦
        (hchain.total i.2 j.2).elim (fun hij ↦ ⟨j, hij, le_rfl⟩) (fun hji ↦ ⟨i, le_rfl, hji⟩)
      let U := directedUnion (fun i : c ↦ i.1) hdir
      have hUno : ∀ n : ℕ, ¬(hmulPowSucc x n ⊆ (U : Set R)) := by
        intro n hsub
        rcases MultiplicativeHyperring.hmulPowSucc_nonempty x n with ⟨z, hz⟩
        rcases mem_directedUnion.mp (hsub hz) with ⟨⟨K, hK⟩, hzK⟩
        apply (hcS hK).2.2 n
        rw [hmulPowSucc_eq_hmulList₁] at hz ⊢
        exact (hcS hK).1 x (List.replicate n x) ⟨z, hz, hzK⟩
      refine ⟨U, ⟨isCHyperideal_directedUnion hdir fun i ↦ (hcS i.2).1,
          fun _ hz ↦ mem_directedUnion.mpr ⟨⟨y, hyc⟩, (hcS hyc).2.1 hz⟩, hUno⟩,
        fun K hK _ hz ↦ mem_directedUnion.mpr ⟨⟨K, hK⟩, hz⟩⟩) I hI_mem
    have hP_mem := hPmax.prop
    have hPp : P.IsProper := by
      intro htop
      apply hP_mem.2.2 0
      rw [htop]
      intro _ _
      exact mem_top _
    have hPprime : P.IsPrimeC := by
      refine ⟨hPp, hP_mem.1, fun a b hab ↦ ?_⟩
      by_contra hneither
      push Not at hneither
      have hPa : P < P.cInsert a :=
        lt_of_le_of_ne (P.le_cInsert a) fun heq ↦ hneither.1 (heq ▸ P.mem_cInsert_self a)
      have hPb : P < P.cInsert b :=
        lt_of_le_of_ne (P.le_cInsert b) fun heq ↦ hneither.2 (heq ▸ P.mem_cInsert_self b)
      have hma : ∃ m : ℕ, hmulPowSucc x m ⊆ (P.cInsert a : Set R) := by
        by_contra hnoa
        push Not at hnoa
        exact hPmax.not_gt ⟨P.isCHyperideal_cInsert a, hP_mem.2.1.trans hPa.le, hnoa⟩ hPa
      have hnb : ∃ n : ℕ, hmulPowSucc x n ⊆ (P.cInsert b : Set R) := by
        by_contra hnob
        push Not at hnob
        exact hPmax.not_gt ⟨P.isCHyperideal_cInsert b, hP_mem.2.1.trans hPb.le, hnob⟩ hPb
      rcases hma with ⟨m, hm⟩
      rcases hnb with ⟨n, hn⟩
      apply hP_mem.2.2 (m + n + 1)
      rw [← MultiplicativeHyperring.hmulPowSucc_add]
      exact (hmulSet_mono hm hn).trans (hmulSet_cInsert_subset hP_mem.1 hab)
    have hxP : x ∈ P := mem_sInf.mp hx P ⟨hPprime, hP_mem.2.1⟩
    exact hP_mem.2.2 0 (by simpa using hxP)
  · rintro ⟨n, hn⟩
    refine mem_sInf.mpr fun P hP ↦ ?_
    exact (hP.1.hmulPowSucc_subset_iff x n).mp (hn.trans hP.2)

/-- For every $\mathbf{C}$-hyperideal `I` in a commutative multiplicative hyperring, the
$\mathbf{C}$-prime radical coincides with the general prime radical `I.primeRadical`. -/
theorem cPrimeRadical_eq_primeRadical_of_isCHyperideal {I : Hyperideal R}
    (hI : I.IsCHyperideal) : cPrimeRadical I = I.primeRadical :=
  SetLike.ext fun _ ↦
    (mem_cPrimeRadical_iff_exists_hmulPowSucc hI).trans
      (mem_primeRadical_iff_of_isCHyperideal hI).symm

end CommPrimeAndRadical

/-! ### Section 3: Quasi-Primary and 2-Absorbing Primary $\mathbf{C}$-Hyperideals -/

section PrimaryDefs
variable {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R]

/-- A $\mathbf{C}$-hyperideal `I` is quasi-primary if `I` is proper and `cPrimeRadical I` is a
prime $\mathbf{C}$-hyperideal. -/
@[expose] def IsQuasiPrimary (I : Hyperideal R) : Prop :=
  I.IsProper ∧ I.IsCHyperideal ∧ (cPrimeRadical I).IsPrimeC

/-- A $\mathbf{C}$-hyperideal `I` is 2-absorbing if `I` is proper and `x ∘ (y ∘ z) ⊆ I` implies
`x ∘ y ⊆ I`, `x ∘ z ⊆ I`, or `y ∘ z ⊆ I`. -/
@[expose] def IsTwoAbsorbing (I : Hyperideal R) : Prop :=
  I.IsProper ∧ I.IsCHyperideal ∧
    ∀ x y z : R, hmulLeft x (HyperMul.hmul y z) ⊆ (I : Set R) →
      HyperMul.hmul x y ⊆ (I : Set R) ∨ HyperMul.hmul x z ⊆ (I : Set R) ∨
        HyperMul.hmul y z ⊆ (I : Set R)

/-- A $\mathbf{C}$-hyperideal `I` is 2-absorbing primary if `I` is proper and `x ∘ (y ∘ z) ⊆ I`
implies `x ∘ y ⊆ I`, `x ∘ z ⊆ cPrimeRadical I`, or `y ∘ z ⊆ cPrimeRadical I`. -/
@[expose] def IsTwoAbsorbingPrimary (I : Hyperideal R) : Prop :=
  I.IsProper ∧ I.IsCHyperideal ∧
    ∀ x y z : R, hmulLeft x (HyperMul.hmul y z) ⊆ (I : Set R) →
      HyperMul.hmul x y ⊆ (I : Set R) ∨ HyperMul.hmul x z ⊆ (cPrimeRadical I : Set R) ∨
        HyperMul.hmul y z ⊆ (cPrimeRadical I : Set R)

end PrimaryDefs

section PrimaryTheorems
variable {R : Type*} [AddCommGroup R] [CommMultiplicativeHyperring R]

private lemma hmulPowSucc_subset_hpowSetPos {S : Set R} {u : R} (hu : u ∈ S) (k : ℕ) :
    hmulPowSucc u k ⊆ hpowSetPos S k := by
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    rw [MultiplicativeHyperring.hmulPowSucc_succ_left, hpowSetPos_succ, ← hmulSet_singleton_left]
    exact hmulSet_mono (Set.singleton_subset_iff.mpr hu) ih

private lemma hpowSetPos_hmulLeft (x y z : R) (k : ℕ) :
    hpowSetPos (hmulLeft x (HyperMul.hmul y z)) k =
      hmulSet (hmulPowSucc x k) (hmulSet (hmulPowSucc y k) (hmulPowSucc z k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hpowSetPos_succ, ih, MultiplicativeHyperring.hmulPowSucc_succ_left,
      MultiplicativeHyperring.hmulPowSucc_succ_left,
      MultiplicativeHyperring.hmulPowSucc_succ_left,
      ← hmulSet_singleton_left x, ← hmulSet_singleton_left y, ← hmulSet_singleton_left z,
      MultiplicativeHyperring.hmulSet_hmulSet_comm {x},
      MultiplicativeHyperring.hmulSet_hmulSet_comm {y}]
    simp only [hmulSet_singleton_left, hmulSet_singleton_right, hmulRight_singleton]

private lemma hpowSetPos_hmulPowSucc_subset (u : R) (m k : ℕ) :
    ∃ N : ℕ, hpowSetPos (hmulPowSucc u k) m ⊆ hmulPowSucc u N := by
  induction m with
  | zero => exact ⟨k, Set.Subset.rfl⟩
  | succ m ih =>
    rcases ih with ⟨N, hN⟩
    refine ⟨k + N + 1, ?_⟩
    rw [hpowSetPos_succ, ← MultiplicativeHyperring.hmulPowSucc_add]
    exact hmulSet_mono Set.Subset.rfl hN

private lemma hmulSet_hmulPowSucc_eq_hmulList₁ (a b : R) (k : ℕ) :
    hmulSet (hmulPowSucc a k) (hmulPowSucc b k) =
      hmulList₁ a (List.replicate k a ++ b :: List.replicate k b) := by
  rw [hmulPowSucc_eq_hmulList₁, hmulPowSucc_eq_hmulList₁, hmulSet_hmulList₁]

private lemma hmulSet_hmulPowSucc_triple_eq_hmulList₁ (a b c : R) (k : ℕ) :
    hmulSet (hmulPowSucc a k) (hmulSet (hmulPowSucc b k) (hmulPowSucc c k)) =
      hmulList₁ a
        (List.replicate k a ++ b :: (List.replicate k b ++ c :: List.replicate k c)) := by
  rw [hmulSet_hmulPowSucc_eq_hmulList₁, hmulPowSucc_eq_hmulList₁, hmulSet_hmulList₁]

private lemma not_hmul_subset_cPrimeRadical_of_mem_hmulPowSucc {I : Hyperideal R}
    (hI : I.IsCHyperideal) {p q : R} (hpq : ¬(HyperMul.hmul p q ⊆ (cPrimeRadical I : Set R)))
    {k : ℕ} {a c : R} (ha : a ∈ hmulPowSucc p k) (hc : c ∈ hmulPowSucc q k) :
    ¬(HyperMul.hmul a c ⊆ (cPrimeRadical I : Set R)) := by
  intro hsub
  rcases Set.not_subset.mp hpq with ⟨u, hu_mem, hu_not⟩
  apply hu_not
  change u ∈ cPrimeRadical I
  rw [mem_cPrimeRadical_iff_exists_hmulPowSucc hI]
  rcases MultiplicativeHyperring.hmul_nonempty a c with ⟨w₀, hw₀⟩
  have hradsub : hmulSet (hmulPowSucc p k) (hmulPowSucc q k) ⊆ (cPrimeRadical I : Set R) := by
    rw [hmulSet_hmulPowSucc_eq_hmulList₁]
    refine (isCHyperideal_cPrimeRadical I) p (List.replicate k p ++ q :: List.replicate k q) ?_
    refine ⟨w₀, ?_, hsub hw₀⟩
    rw [← hmulSet_hmulPowSucc_eq_hmulList₁]
    exact subset_hmulSet_of_mem ha hc hw₀
  have hpow_rad : hmulPowSucc u k ⊆ (cPrimeRadical I : Set R) :=
    (hmulPowSucc_subset_hpowSetPos hu_mem k).trans
      (by rw [MultiplicativeHyperring.hpowSetPos_hmul]; exact hradsub)
  rcases MultiplicativeHyperring.hmulPowSucc_nonempty u k with ⟨w, hw⟩
  rcases (mem_cPrimeRadical_iff_exists_hmulPowSucc hI).mp (hpow_rad hw) with ⟨m, hm⟩
  rcases hpowSetPos_hmulPowSucc_subset u m k with ⟨N, hN⟩
  rcases MultiplicativeHyperring.hmulPowSucc_nonempty w m with ⟨q', hq'⟩
  refine ⟨N, ?_⟩
  rw [hmulPowSucc_eq_hmulList₁]
  refine hI u (List.replicate N u) ⟨q', ?_, hm hq'⟩
  rw [← hmulPowSucc_eq_hmulList₁]
  exact hN (hmulPowSucc_subset_hpowSetPos hw m hq')

private lemma exists_mem_hmulPowSucc_not_subset {I : Hyperideal R} (hI : I.IsCHyperideal)
    {p q : R} (hpq : ¬(HyperMul.hmul p q ⊆ (cPrimeRadical I : Set R))) (k : ℕ) :
    ∃ a ∈ hmulPowSucc p k, ∃ c ∈ hmulPowSucc q k, ¬(HyperMul.hmul a c ⊆ (I : Set R)) := by
  rcases Set.not_subset.mp hpq with ⟨u, hu_mem, hu_not⟩
  have hnot_k : ¬(hmulSet (hmulPowSucc p k) (hmulPowSucc q k) ⊆ (I : Set R)) := by
    intro hsub
    apply hu_not
    change u ∈ cPrimeRadical I
    rw [mem_cPrimeRadical_iff_exists_hmulPowSucc hI]
    refine ⟨k, (hmulPowSucc_subset_hpowSetPos hu_mem k).trans ?_⟩
    rw [MultiplicativeHyperring.hpowSetPos_hmul]
    exact hsub
  by_contra hall
  push Not at hall
  apply hnot_k
  rintro w hw
  rcases mem_hmulSet_iff.mp hw with ⟨a, ha, c, hc, hwac⟩
  exact hall a ha c hc hwac

/-- The $\mathbf{C}$-prime radical of any 2-absorbing primary $\mathbf{C}$-hyperideal in a
commutative multiplicative hyperring with weak identity is 2-absorbing (Anbarloei 2017). -/
theorem IsTwoAbsorbingPrimary.isTwoAbsorbing_cPrimeRadical [One R] [IsHyperringIdentity R]
    {I : Hyperideal R} (hI : I.IsTwoAbsorbingPrimary) :
    (cPrimeRadical I).IsTwoAbsorbing := by
  have hradp : (cPrimeRadical I).IsProper := by
    rw [isProper_iff_one_not_mem]
    intro h1
    rcases (mem_cPrimeRadical_iff_exists_hmulPowSucc hI.2.1).mp h1 with ⟨n, hn⟩
    have h1pow : ∀ m : ℕ, (1 : R) ∈ hmulPowSucc (1 : R) m := by
      intro m
      induction m with
      | zero => exact Set.mem_singleton 1
      | succ m ih =>
        rw [MultiplicativeHyperring.hmulPowSucc_succ_left]
        exact MultiplicativeHyperring.mem_hmulLeft_one ih
    exact (isProper_iff_one_not_mem.mp hI.1) (hn (h1pow n))
  refine ⟨hradp, isCHyperideal_cPrimeRadical I, fun x y z hxyz ↦ ?_⟩
  by_cases hxz : HyperMul.hmul x z ⊆ (cPrimeRadical I : Set R)
  · exact Or.inr (Or.inl hxz)
  by_cases hyz : HyperMul.hmul y z ⊆ (cPrimeRadical I : Set R)
  · exact Or.inr (Or.inr hyz)
  left
  rcases MultiplicativeHyperring.hmul_nonempty y z with ⟨yz₀, hyz₀⟩
  rcases MultiplicativeHyperring.hmul_nonempty x yz₀ with ⟨u, hu⟩
  have hu_mem : u ∈ hmulLeft x (HyperMul.hmul y z) := mem_hmulLeft_iff.mpr ⟨yz₀, hyz₀, hu⟩
  rcases (mem_cPrimeRadical_iff_exists_hmulPowSucc hI.2.1).mp (hxyz hu_mem) with ⟨k, hk⟩
  have htriple :
      hmulSet (hmulPowSucc x k) (hmulSet (hmulPowSucc y k) (hmulPowSucc z k)) ⊆ (I : Set R) := by
    rcases MultiplicativeHyperring.hmulPowSucc_nonempty u k with ⟨w, hw⟩
    have hw_in := hmulPowSucc_subset_hpowSetPos hu_mem k hw
    rw [hpowSetPos_hmulLeft] at hw_in
    rw [hmulSet_hmulPowSucc_triple_eq_hmulList₁] at hw_in ⊢
    exact hI.2.1 x _ ⟨w, hw_in, hk hw⟩
  rcases exists_mem_hmulPowSucc_not_subset hI.2.1 hxz k with ⟨a₁, ha₁, c₁, hc₁, _⟩
  rcases exists_mem_hmulPowSucc_not_subset hI.2.1 hyz k with ⟨a₂, ha₂, c₂, hc₂, _⟩
  have finish_from_ab : HyperMul.hmul a₁ a₂ ⊆ (I : Set R) →
      HyperMul.hmul x y ⊆ (cPrimeRadical I : Set R) := by
    intro ha₁a₂ w hw
    change w ∈ cPrimeRadical I
    rw [mem_cPrimeRadical_iff_exists_hmulPowSucc hI.2.1]
    refine ⟨k, (hmulPowSucc_subset_hpowSetPos hw k).trans ?_⟩
    rw [MultiplicativeHyperring.hpowSetPos_hmul, hmulSet_hmulPowSucc_eq_hmulList₁]
    rcases MultiplicativeHyperring.hmul_nonempty a₁ a₂ with ⟨q, hq⟩
    refine hI.2.1 x (List.replicate k x ++ y :: List.replicate k y) ⟨q, ?_, ha₁a₂ hq⟩
    rw [← hmulSet_hmulPowSucc_eq_hmulList₁]
    exact subset_hmulSet_of_mem ha₁ ha₂ hq
  have hstep : ∀ c : R, hmulLeft a₁ (HyperMul.hmul a₂ c) ⊆ (I : Set R) →
      ¬(HyperMul.hmul a₁ c ⊆ (cPrimeRadical I : Set R)) →
      ¬(HyperMul.hmul a₂ c ⊆ (cPrimeRadical I : Set R)) →
      HyperMul.hmul a₁ a₂ ⊆ (I : Set R) := by
    intro c htrip h1c h2c
    rcases hI.2.2 a₁ a₂ c htrip with h | h | h
    · exact h
    · exact absurd h h1c
    · exact absurd h h2c
  by_cases ha₁c₂ : HyperMul.hmul a₁ c₂ ⊆ (I : Set R)
  · by_cases ha₂c₁ : HyperMul.hmul a₂ c₁ ⊆ (I : Set R)
    · apply finish_from_ab
      refine hstep (c₁ + c₂) ?_ ?_ ?_
      · intro w hw
        rcases mem_hmulLeft_iff.mp hw with ⟨q, hq, hwq⟩
        rcases Set.mem_add.mp (MultiplicativeHyperring.hmul_add_subset' a₂ c₁ c₂ hq) with
          ⟨q₁, hq₁, q₂, hq₂, rfl⟩
        rcases Set.mem_add.mp (MultiplicativeHyperring.hmul_add_subset' a₁ q₁ q₂ hwq) with
          ⟨w₁, hw₁, w₂, hw₂, rfl⟩
        refine add_mem (htriple ?_) (htriple ?_)
        · exact mem_hmulSet_iff.mpr ⟨a₁, ha₁, q₁,
            mem_hmulSet_iff.mpr ⟨a₂, ha₂, c₁, hc₁, hq₁⟩, hw₁⟩
        · exact mem_hmulSet_iff.mpr ⟨a₁, ha₁, q₂,
            mem_hmulSet_iff.mpr ⟨a₂, ha₂, c₂, hc₂, hq₂⟩, hw₂⟩
      · intro hrad_sum
        apply not_hmul_subset_cPrimeRadical_of_mem_hmulPowSucc hI.2.1 hxz ha₁ hc₁
        intro w hw
        have hw' : w ∈ HyperMul.hmul a₁ ((c₁ + c₂) - c₂) := by simpa using hw
        rcases Set.mem_sub.mp (MultiplicativeHyperring.hmul_sub_subset a₁ (c₁ + c₂) c₂ hw') with
          ⟨u₁, hu₁, u₂, hu₂, rfl⟩
        exact sub_mem (hrad_sum hu₁) (le_cPrimeRadical I (ha₁c₂ hu₂))
      · intro hrad_sum
        apply not_hmul_subset_cPrimeRadical_of_mem_hmulPowSucc hI.2.1 hyz ha₂ hc₂
        intro w hw
        have hw' : w ∈ HyperMul.hmul a₂ ((c₁ + c₂) - c₁) := by simpa using hw
        rcases Set.mem_sub.mp (MultiplicativeHyperring.hmul_sub_subset a₂ (c₁ + c₂) c₁ hw') with
          ⟨u₁, hu₁, u₂, hu₂, rfl⟩
        exact sub_mem (hrad_sum hu₁) (le_cPrimeRadical I (ha₂c₁ hu₂))
    · apply finish_from_ab
      refine hstep c₁ ?_ (not_hmul_subset_cPrimeRadical_of_mem_hmulPowSucc hI.2.1 hxz ha₁ hc₁)
        (not_hmul_subset_cPrimeRadical_of_mem_hmulPowSucc hI.2.1 hyz ha₂ hc₁)
      intro w hw
      rcases mem_hmulLeft_iff.mp hw with ⟨q, hq, hwq⟩
      exact htriple (mem_hmulSet_iff.mpr ⟨a₁, ha₁, q,
        mem_hmulSet_iff.mpr ⟨a₂, ha₂, c₁, hc₁, hq⟩, hwq⟩)
  · apply finish_from_ab
    refine hstep c₂ ?_ (not_hmul_subset_cPrimeRadical_of_mem_hmulPowSucc hI.2.1 hxz ha₁ hc₂)
      (not_hmul_subset_cPrimeRadical_of_mem_hmulPowSucc hI.2.1 hyz ha₂ hc₂)
    intro w hw
    rcases mem_hmulLeft_iff.mp hw with ⟨q, hq, hwq⟩
    exact htriple (mem_hmulSet_iff.mpr ⟨a₁, ha₁, q,
      mem_hmulSet_iff.mpr ⟨a₂, ha₂, c₂, hc₂, hq⟩, hwq⟩)

end PrimaryTheorems

end PaperLib.Hyperring.Hyperideal

end
