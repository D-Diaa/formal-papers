module

public import PaperLib.GroupTheory.GeometricGroupTheory.SchreierGraph
public import PaperLib.GroupTheory.SemidirectProduct.Atoroidal
public import PaperLib.Meta.Megatheorem

import PaperLib.GroupTheory.SemidirectProduct.Rank

/-!
# One-Endedness of Free-by-Cyclic Groups and Brinkmann's Hyperbolicity Theorem

This module develops two structural pillars for cyclic semidirect products `FreeByCyclic`:

1. **Unconditional One-Endedness of `FreeByCyclic`**: for every finitely generated infinite
   group $N$ and every automorphism $\Phi \in \mathrm{Aut}(N)$, the semidirect product
   $N \rtimes_\Phi \mathbb{Z}$ (`FreeByCyclic N Φ`) is one-ended
   (`FreeByCyclic.pairEndCount_eq_one`, `FreeByCyclic.endCount_mulCayley_eq_one`), with explicit
   unconditional specialization to `FreeGroup (Fin d)` for $d \ge 1$
   (`FreeByCyclic.pairEndCount_freeGroup_eq_one`,
   `FreeByCyclic.endCount_mulCayley_freeGroup_eq_one`) and sharpness at $d = 0$
   (`FreeByCyclic.pairEndCount_freeGroup_fin_zero`).
2. **Brinkmann's Hyperbolicity Megatheorem and Corollaries**: records Brinkmann's theorem
   (`FreeByCyclic.brinkmann_isWordHyperbolicGroup`: for every $d \in \mathbb{N}$ and atoroidal
   $\Phi \in \mathrm{Aut}(F_d)$, `FreeByCyclic (FreeGroup (Fin d)) Φ` is word-hyperbolic) and
   derives `FreeByCyclic.isWordHyperbolicGroup_of_outAut` and
   `FreeByCyclic.isNonElementaryHyperbolic_of_isAtoroidal`, together with unmarked low-rank base
   cases ($d \le 1$) and the non-atoroidal sharpness counterexample ($\Phi = 1$, $d \ge 1$) proved
   under standard Lean axioms.

## Main declarations

- `FreeByCyclic.endCount_mulCayley_eq_one`, `FreeByCyclic.pairEndCount_eq_one`,
  `FreeByCyclic.infinite_freeGroup_of_one_le`,
  `FreeByCyclic.endCount_mulCayley_freeGroup_eq_one`,
  `FreeByCyclic.pairEndCount_freeGroup_eq_one`,
  `FreeByCyclic.pairEndCount_freeGroup_fin_zero`:
  unconditional one-endedness of `FreeByCyclic N Φ` for finitely generated infinite $N$ and
  sharpness at rank $0$.
- `FreeByCyclic.brinkmann_isWordHyperbolicGroup` (`megatheorem`),
  `FreeByCyclic.isWordHyperbolicGroup_of_outAut`,
  `FreeByCyclic.isNonElementaryHyperbolic_of_isAtoroidal`:
  Brinkmann's hyperbolicity theorem and its outer-automorphism and non-elementary hyperbolicity
  corollaries.
- `FreeByCyclic.isWordHyperbolicGroup_of_le_one`,
  `FreeByCyclic.not_isAtoroidal_and_not_isWordHyperbolicGroup_one`:
  unmarked base-case ($d \le 1$) and hypothesis-sharpness ($\Phi = 1$, $d \ge 1$) theorems proved
  under standard Lean axioms.
-/

public section

namespace FreeByCyclic

/-! ### Section 1: Unconditional One-Endedness of `FreeByCyclic` -/

section OneEnded

@[instance_reducible]
private noncomputable def locallyFiniteMulCayleyOfFinite {Γ : Type*} [Group Γ] {S : Set Γ}
    (hFin : S.Finite) : (SimpleGraph.mulCayley S).LocallyFinite :=
  fun u ↦
    (((hFin.union hFin.inv).image (u * ·)).subset fun v hv ↦ by
      rcases (SimpleGraph.mulCayley_adj S u v).mp hv with ⟨-, h | h⟩
      · exact ⟨u⁻¹ * v, Or.inl h, mul_inv_cancel_left u v⟩
      · refine ⟨(v⁻¹ * u)⁻¹, Or.inr (Set.inv_mem_inv.mpr h), ?_⟩
        dsimp only; rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]).fintype

private lemma mem_componentCompl_of_int_step {V : Type*} {X : SimpleGraph V} {K : Set V}
    {C : X.ComponentCompl K} (f : ℤ → V) (hf_notK : ∀ k : ℤ, f k ∉ K)
    (hf_adj : ∀ k : ℤ, X.Adj (f k) (f (k + 1))) {k₁ k₂ : ℤ} (h1 : f k₁ ∈ C) : f k₂ ∈ C := by
  have hfwd : ∀ d : ℕ, ∀ k : ℤ, f k ∈ C → f (k + d) ∈ C := fun d ↦ by
    induction d with
    | zero => intro k hk; simpa using hk
    | succ d ih =>
      intro k hk
      have heq : k + ((d + 1 : ℕ) : ℤ) = (k + d) + 1 := by push_cast; omega
      exact heq ▸ SimpleGraph.ComponentCompl.mem_of_adj _ _ (ih k hk) (hf_notK _) (hf_adj (k + d))
  have hbwd : ∀ d : ℕ, ∀ k : ℤ, f k ∈ C → f (k - d) ∈ C := fun d ↦ by
    induction d with
    | zero => intro k hk; simpa using hk
    | succ d ih =>
      intro k hk
      have heq : k - ((d + 1 : ℕ) : ℤ) + 1 = k - d := by push_cast; omega
      exact SimpleGraph.ComponentCompl.mem_of_adj _ _ (ih k hk) (hf_notK _) (heq ▸ (hf_adj _).symm)
  rcases le_total k₁ k₂ with hle | hge
  · exact (show k₁ + ((k₂ - k₁).toNat : ℤ) = k₂ by omega) ▸ hfwd (k₂ - k₁).toNat k₁ h1
  · exact (show k₁ - ((k₁ - k₂).toNat : ℤ) = k₂ by omega) ▸ hbwd (k₁ - k₂).toNat k₁ h1

private lemma stdGenSet_finite {N : Type*} [Group N] (Φ : MulAut N) {S_N : Set N}
    (hSN : S_N.Finite) :
    ((SemidirectProduct.inl '' S_N : Set (FreeByCyclic N Φ)) ∪ {t Φ, (t Φ)⁻¹}).Finite :=
  (hSN.image _).union ((Set.finite_singleton _).insert _)

private lemma stdGenSet_closure_eq_top {N : Type*} [Group N] (Φ : MulAut N) {S_N : Set N}
    (hGen : Subgroup.closure S_N = ⊤) :
    Subgroup.closure
      ((SemidirectProduct.inl '' S_N : Set (FreeByCyclic N Φ)) ∪ {t Φ, (t Φ)⁻¹}) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [← eq_inl_mul_t_zpow Φ g]
  refine Subgroup.mul_mem _ ?_ ?_
  · have hmem : g.left ∈ Subgroup.closure S_N := by rw [hGen]; trivial
    have himg : SemidirectProduct.inl g.left ∈
        Subgroup.closure (SemidirectProduct.inl '' S_N : Set (FreeByCyclic N Φ)) := by
      rw [← MonoidHom.map_closure]
      exact Subgroup.mem_map.mpr ⟨g.left, hmem, rfl⟩
    exact Subgroup.closure_mono Set.subset_union_left himg
  · exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Or.inr (Set.mem_insert (t Φ) _))) _

private lemma mulCayley_std_endCount_eq_one {N : Type*} [Group N] [Infinite N] (Φ : MulAut N)
    {S_N : Set N} (hSN : Group.IsFiniteSymmGenSet S_N) :
    (SimpleGraph.mulCayley
      ((SemidirectProduct.inl '' S_N : Set (FreeByCyclic N Φ)) ∪ {t Φ, (t Φ)⁻¹})).endCount = 1 := by
  classical
  let G := FreeByCyclic N Φ
  let S : Set G := (SemidirectProduct.inl '' S_N : Set G) ∪ {t Φ, (t Φ)⁻¹}
  let X := SimpleGraph.mulCayley S
  have hFinS : S.Finite := stdGenSet_finite Φ hSN.finite
  have hGenS : Subgroup.closure S = ⊤ := stdGenSet_closure_eq_top Φ hSN.closure_eq_top
  let _ : X.LocallyFinite := locallyFiniteMulCayleyOfFinite hFinS
  have hconnX : X.Connected :=
    (SimpleGraph.rightCayleyInvIso S).connected_iff.mp
      ((SimpleGraph.cosetSchreierBotIsoRightCayley S).connected_iff.mp
        (SimpleGraph.connected_cosetSchreier ⊥ hGenS))
  have _ : Fact X.Preconnected := ⟨hconnX.preconnected⟩
  have _ : Infinite G := Infinite.of_injective SemidirectProduct.inl SemidirectProduct.inl_injective
  have hge : 1 ≤ X.endCount := SimpleGraph.one_le_endCount_of_infinite X
  have hadj_vert : ∀ (w : N) (m : ℤ),
      X.Adj (⟨w, Multiplicative.ofAdd m⟩ : G) (⟨w, Multiplicative.ofAdd (m + 1)⟩ : G) :=
    fun w m ↦ by
      rw [SimpleGraph.mulCayley_adj]
      refine ⟨fun h ↦ by
        have h' := congrArg (fun g : G ↦ Multiplicative.toAdd g.right) h
        simp only [toAdd_ofAdd] at h'; omega, Or.inl (Or.inr ?_)⟩
      have heq : (⟨w, Multiplicative.ofAdd m⟩ : G)⁻¹ *
          (⟨w, Multiplicative.ofAdd (m + 1)⟩ : G) = t Φ := by
        apply SemidirectProduct.ext
        · simp
        · change Multiplicative.ofAdd (-m) * Multiplicative.ofAdd (m + 1) = Multiplicative.ofAdd 1
          rw [← ofAdd_add]; congr 1; omega
      rw [heq]; exact Set.mem_insert (t Φ) _
  have hslice_step : ∀ (M : ℤ) {K : Set G} {C : X.ComponentCompl K}
      (hnotK : ∀ u : N, (⟨u, Multiplicative.ofAdd M⟩ : G) ∉ K)
      {s : N} (hs : s ∈ S_N) (x : N),
      (⟨x, Multiplicative.ofAdd M⟩ : G) ∈ C →
      (⟨x * (Φ ^ (-M)) s, Multiplicative.ofAdd M⟩ : G) ∈ C := by
    intro M K C hnotK s hs x hx
    by_cases heq : (⟨x, Multiplicative.ofAdd M⟩ : G) =
        (⟨x * (Φ ^ (-M)) s, Multiplicative.ofAdd M⟩ : G)
    · exact heq ▸ hx
    · refine SimpleGraph.ComponentCompl.mem_of_adj _ _ hx (hnotK _) ?_
      rw [SimpleGraph.mulCayley_adj]
      refine ⟨heq, Or.inl (Or.inl ⟨s, hs, ?_⟩)⟩
      apply SemidirectProduct.ext
      · simp only [SemidirectProduct.left_inl, SemidirectProduct.mul_left,
          SemidirectProduct.inv_left, SemidirectProduct.inv_right, zpowersHom_apply,
          ← ofAdd_neg, toAdd_ofAdd, inv_zpow, zpow_neg, inv_inv, ← map_mul]
        rw [inv_mul_cancel_left]
        exact ((Φ ^ M).apply_symm_apply s).symm
      · change (1 : Multiplicative ℤ) = Multiplicative.ofAdd (-M) * Multiplicative.ofAdd M
        rw [← ofAdd_add, neg_add_cancel, ofAdd_zero]
  have hslice_reach : ∀ (M : ℤ) {K : Set G} {C : X.ComponentCompl K}
      (hnotK : ∀ u : N, (⟨u, Multiplicative.ofAdd M⟩ : G) ∉ K)
      {u₀ u : N}, (⟨u₀, Multiplicative.ofAdd M⟩ : G) ∈ C →
      (⟨u, Multiplicative.ofAdd M⟩ : G) ∈ C := by
    intro M K C hnotK u₀ u hu₀
    let eM : N ≃* N := Φ ^ (-M)
    have hgenM : Subgroup.closure (eM '' S_N) = ⊤ := by
      change Subgroup.closure (eM.toMonoidHom '' S_N) = ⊤
      rw [← MonoidHom.map_closure, hSN.closure_eq_top,
        Subgroup.map_top_of_surjective _ eM.surjective]
    have hmem : u₀⁻¹ * u ∈ Subgroup.closure (eM '' S_N) := by rw [hgenM]; trivial
    have hwalk : ∀ {a : N}, a ∈ Subgroup.closure (eM '' S_N) →
        (∀ x : N, (⟨x, Multiplicative.ofAdd M⟩ : G) ∈ C →
          (⟨x * a, Multiplicative.ofAdd M⟩ : G) ∈ C) ∧
        (∀ x : N, (⟨x, Multiplicative.ofAdd M⟩ : G) ∈ C →
          (⟨x * a⁻¹, Multiplicative.ofAdd M⟩ : G) ∈ C) := fun ha ↦ by
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨s, hs, rfl⟩
        have hsinv : s⁻¹ ∈ S_N := by
          rw [← hSN.inv_eq_self, Set.mem_inv, inv_inv]; exact hs
        exact ⟨fun x hx ↦ hslice_step M hnotK hs x hx,
          fun x hx ↦ by simpa [eM, map_inv] using hslice_step M hnotK hsinv x hx⟩
      · exact ⟨fun x hx ↦ by simpa using hx, fun x hx ↦ by simpa using hx⟩
      · intro a b _ _ iha ihb
        exact ⟨fun x hx ↦ by simpa [mul_assoc] using ihb.1 (x * a) (iha.1 x hx),
          fun x hx ↦ by simpa [mul_inv_rev, mul_assoc] using iha.2 (x * b⁻¹) (ihb.2 x hx)⟩
      · intro a _ iha
        exact ⟨iha.2, fun x hx ↦ by simpa [inv_inv] using iha.1 x hx⟩
    simpa using (hwalk hmem).1 u₀ hu₀
  have hle : X.endCount ≤ 1 := by
    rw [SimpleGraph.endCount_le_iff]
    intro K
    let M : ℕ := (K.sup fun g : G ↦ (Multiplicative.toAdd g.right).natAbs) + 1
    let B_N : Finset N := K.image SemidirectProduct.left
    have hnotK_high : ∀ (w : N) (m : ℤ), M ≤ m.natAbs →
        (⟨w, Multiplicative.ofAdd m⟩ : G) ∉ (K : Set G) := fun w m hm hmem ↦ by
      have hsup := Finset.le_sup (f := fun g : G ↦ (Multiplicative.toAdd g.right).natAbs)
        (Finset.mem_coe.mp hmem)
      simp only [toAdd_ofAdd] at hsup
      omega
    have hnotK_slice : ∀ u : N, (⟨u, Multiplicative.ofAdd (M : ℤ)⟩ : G) ∉ (K : Set G) :=
      fun u ↦ hnotK_high u (M : ℤ) (by simp)
    have hnotK_neg_slice : ∀ u : N, (⟨u, Multiplicative.ofAdd (-(M : ℤ))⟩ : G) ∉ (K : Set G) :=
      fun u ↦ hnotK_high u (-(M : ℤ)) (by simp)
    have hnotK_vert : ∀ {w : N}, w ∉ B_N → ∀ m : ℤ,
        (⟨w, Multiplicative.ofAdd m⟩ : G) ∉ (K : Set G) := fun {w} hw m hmem ↦
      hw (Finset.mem_image.mpr ⟨_, Finset.mem_coe.mp hmem, rfl⟩)
    have hanchor : (⟨1, Multiplicative.ofAdd (M : ℤ)⟩ : G) ∉ (K : Set G) := hnotK_slice 1
    let C₀ : X.ComponentCompl (K : Set G) := X.componentComplMk hanchor
    have hanchor_mem : (⟨1, Multiplicative.ofAdd (M : ℤ)⟩ : G) ∈ C₀ :=
      X.componentComplMk_mem hanchor
    obtain ⟨w_out, hw_out⟩ := Infinite.exists_notMem_finset B_N
    have hneg_slice : ∀ u : N, (⟨u, Multiplicative.ofAdd (-(M : ℤ))⟩ : G) ∈ C₀ := fun u ↦ by
      have hw_M : (⟨w_out, Multiplicative.ofAdd (M : ℤ)⟩ : G) ∈ C₀ :=
        hslice_reach (M : ℤ) hnotK_slice hanchor_mem
      have hw_negM : (⟨w_out, Multiplicative.ofAdd (-(M : ℤ))⟩ : G) ∈ C₀ :=
        mem_componentCompl_of_int_step (fun k : ℤ ↦ (⟨w_out, Multiplicative.ofAdd k⟩ : G))
          (hnotK_vert hw_out) (hadj_vert w_out) hw_M
      exact hslice_reach (-(M : ℤ)) hnotK_neg_slice hw_negM
    have hcofin : ((K : Set G)ᶜ \ (C₀ : Set G)).Finite := by
      let B : Finset G :=
        (B_N ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)).image
          fun p : N × ℤ ↦ (⟨p.1, Multiplicative.ofAdd p.2⟩ : G)
      refine B.finite_toSet.subset fun g hg ↦ ?_
      let w : N := g.left
      let m : ℤ := Multiplicative.toAdd g.right
      have hg_eq : (⟨w, Multiplicative.ofAdd m⟩ : G) = g :=
        SemidirectProduct.ext rfl (ofAdd_toAdd g.right)
      have hbox : w ∈ B_N ∧ m.natAbs < M := by
        by_contra hnot
        apply hg.2
        rw [← hg_eq]
        by_cases hw : w ∈ B_N
        · have hm_ge : M ≤ m.natAbs := Nat.le_of_not_lt ((not_and.mp hnot) hw)
          rcases le_or_gt 0 m with hm_pos | hm_neg
          · have hMm : (M : ℤ) ≤ m := by
              have : (M : ℤ) ≤ (m.natAbs : ℤ) := Int.ofNat_le.mpr hm_ge
              omega
            have hwM : (⟨w, Multiplicative.ofAdd (M : ℤ)⟩ : G) ∈ C₀ :=
              hslice_reach (M : ℤ) hnotK_slice hanchor_mem
            have hstep_up : ∀ d : ℕ, (⟨w, Multiplicative.ofAdd ((M : ℤ) + d)⟩ : G) ∈ C₀ :=
              fun d ↦ by
                induction d with
                | zero => simpa using hwM
                | succ d ih =>
                  have heq : (M : ℤ) + ((d + 1 : ℕ) : ℤ) = ((M : ℤ) + d) + 1 := by
                    push_cast; omega
                  exact heq ▸ SimpleGraph.ComponentCompl.mem_of_adj _ _ ih
                    (hnotK_high w _ (by omega)) (hadj_vert w ((M : ℤ) + d))
            exact (show (M : ℤ) + ((m - M).toNat : ℤ) = m by omega) ▸
              hstep_up (m - M).toNat
          · have hmM : m ≤ -(M : ℤ) := by
              have : (M : ℤ) ≤ (m.natAbs : ℤ) := Int.ofNat_le.mpr hm_ge
              omega
            have hw_negM : (⟨w, Multiplicative.ofAdd (-(M : ℤ))⟩ : G) ∈ C₀ := hneg_slice w
            have hstep_dn : ∀ d : ℕ, (⟨w, Multiplicative.ofAdd (-(M : ℤ) - d)⟩ : G) ∈ C₀ :=
              fun d ↦ by
                induction d with
                | zero => simpa using hw_negM
                | succ d ih =>
                  have heq : -(M : ℤ) - ((d + 1 : ℕ) : ℤ) + 1 = -(M : ℤ) - d := by
                    push_cast; omega
                  exact SimpleGraph.ComponentCompl.mem_of_adj _ _ ih
                    (hnotK_high w _ (by omega)) (heq ▸ (hadj_vert w _).symm)
            exact (show -(M : ℤ) - ((-(M : ℤ) - m).toNat : ℤ) = m by omega) ▸
              hstep_dn (-(M : ℤ) - m).toNat
        · have hwM : (⟨w, Multiplicative.ofAdd (M : ℤ)⟩ : G) ∈ C₀ :=
            hslice_reach (M : ℤ) hnotK_slice hanchor_mem
          exact mem_componentCompl_of_int_step (fun k : ℤ ↦ (⟨w, Multiplicative.ofAdd k⟩ : G))
            (hnotK_vert hw) (hadj_vert w) hwM
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(w, m), ?_, hg_eq⟩)
      exact Finset.mem_product.mpr ⟨hbox.1, Finset.mem_Icc.mpr (by omega)⟩
    have : Subsingleton {C : X.ComponentCompl (K : Set G) // (C : Set G).Infinite} :=
      ⟨fun ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ ↦ Subtype.ext
        ((SimpleGraph.ComponentCompl.eq_of_cofinite_supp hcofin hC₁).trans
          (SimpleGraph.ComponentCompl.eq_of_cofinite_supp hcofin hC₂).symm)⟩
    exact ENat.card_le_one
  exact le_antisymm hle hge

/-- **One-Endedness of `FreeByCyclic` (Pair End Count)**: for every finitely generated infinite
group $N$ and every automorphism $\Phi \in \mathrm{Aut}(N)$, the cyclic semidirect product
`FreeByCyclic N Φ` has `Group.pairEndCount (FreeByCyclic N Φ) ⊥ = 1`. -/
theorem pairEndCount_eq_one {N : Type*} [Group N] [Infinite N] [Group.FG N] (Φ : MulAut N) :
    Group.pairEndCount (FreeByCyclic N Φ) ⊥ = 1 := by
  obtain ⟨S_N, hSN⟩ := Group.exists_isFiniteSymmGenSet N
  let S : Set (FreeByCyclic N Φ) :=
    (SemidirectProduct.inl '' S_N : Set (FreeByCyclic N Φ)) ∪ {t Φ, (t Φ)⁻¹}
  rw [Group.pairEndCount_eq_endCount_cosetSchreier ⊥ (stdGenSet_finite Φ hSN.finite)
      (stdGenSet_closure_eq_top Φ hSN.closure_eq_top),
    (SimpleGraph.cosetSchreierBotIsoRightCayley S).endCount_eq,
    (SimpleGraph.rightCayleyInvIso S).endCount_eq]
  exact mulCayley_std_endCount_eq_one Φ hSN

/-- **One-Endedness of `FreeByCyclic` (Cayley Graph End Count)**: for every finitely generated
infinite group $N$, every automorphism $\Phi \in \mathrm{Aut}(N)$, and every finite generating
set $S$ of `FreeByCyclic N Φ`, the Cayley graph `SimpleGraph.mulCayley S` has combinatorial end
count `1`. -/
theorem endCount_mulCayley_eq_one {N : Type*} [Group N] [Infinite N] [Group.FG N] (Φ : MulAut N)
    {S : Set (FreeByCyclic N Φ)} (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) :
    (SimpleGraph.mulCayley S).endCount = 1 := by
  rw [← (SimpleGraph.rightCayleyInvIso S).endCount_eq,
    ← (SimpleGraph.cosetSchreierBotIsoRightCayley S).endCount_eq,
    ← Group.pairEndCount_eq_endCount_cosetSchreier ⊥ hFin hGen]
  exact pairEndCount_eq_one Φ

/-- For every positive rank $d \ge 1$, the free group `FreeGroup (Fin d)` is infinite. -/
theorem infinite_freeGroup_of_one_le {d : ℕ} (hd : 1 ≤ d) : Infinite (FreeGroup (Fin d)) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let f : ℤ → FreeGroup (Fin d) := fun n ↦ FreeGroup.of i₀ ^ n
  let π : FreeGroup (Fin d) →* Multiplicative ℤ :=
    FreeGroup.lift fun i ↦ if i = i₀ then Multiplicative.ofAdd (1 : ℤ) else 1
  have hπ : ∀ n : ℤ, Multiplicative.toAdd (π (f n)) = n := fun n ↦ by
    dsimp [f, π]
    rw [map_zpow]
    simp
  exact Infinite.of_injective f fun m n hmn ↦ by
    have := congrArg (fun x ↦ Multiplicative.toAdd (π x)) hmn
    simpa [hπ] using this

/-- **Specialization to `FreeGroup (Fin d)` ($d \ge 1$, Pair End Count)**: for every
$d \ge 1$ and every automorphism $\Phi \in \mathrm{Aut}(F_d)$, the free-by-cyclic group
`FreeByCyclic (FreeGroup (Fin d)) Φ` has `Group.pairEndCount ... ⊥ = 1`. -/
theorem pairEndCount_freeGroup_eq_one {d : ℕ} (hd : 1 ≤ d)
    (Φ : MulAut (FreeGroup (Fin d))) :
    Group.pairEndCount (FreeByCyclic (FreeGroup (Fin d)) Φ) ⊥ = 1 := by
  have _ : Infinite (FreeGroup (Fin d)) := infinite_freeGroup_of_one_le hd
  have _ : Group.FG (FreeGroup (Fin d)) :=
    Group.fg_iff.mpr ⟨Set.range FreeGroup.of, FreeGroup.closure_range_of _, Set.finite_range _⟩
  exact pairEndCount_eq_one Φ

/-- **Specialization to `FreeGroup (Fin d)` ($d \ge 1$, Cayley Graph End Count)**: for
every $d \ge 1$, every $\Phi \in \mathrm{Aut}(F_d)$, and every finite generating set $S$ of
`FreeByCyclic (FreeGroup (Fin d)) Φ`, `(SimpleGraph.mulCayley S).endCount = 1`. -/
theorem endCount_mulCayley_freeGroup_eq_one {d : ℕ} (hd : 1 ≤ d)
    (Φ : MulAut (FreeGroup (Fin d)))
    {S : Set (FreeByCyclic (FreeGroup (Fin d)) Φ)} (hFin : S.Finite)
    (hGen : Subgroup.closure S = ⊤) :
    (SimpleGraph.mulCayley S).endCount = 1 := by
  have _ : Infinite (FreeGroup (Fin d)) := infinite_freeGroup_of_one_le hd
  have _ : Group.FG (FreeGroup (Fin d)) :=
    Group.fg_iff.mpr ⟨Set.range FreeGroup.of, FreeGroup.closure_range_of _, Set.finite_range _⟩
  exact endCount_mulCayley_eq_one Φ hFin hGen

/-- **Sharpness of `[Infinite N]` ($d = 0$)**: at rank $d = 0$, `FreeGroup (Fin 0)` is
subsingleton (finite), and `FreeByCyclic (FreeGroup (Fin 0)) Φ ≃* Multiplicative ℤ` has
`pairEndCount = 2 ≠ 1`. -/
theorem pairEndCount_freeGroup_fin_zero (Φ : MulAut (FreeGroup (Fin 0))) :
    Group.pairEndCount (FreeByCyclic (FreeGroup (Fin 0)) Φ) ⊥ = 2 := by
  have _ : Subsingleton (FreeGroup (Fin 0)) :=
    ⟨fun x y ↦ by
      have h1 : ∀ w : FreeGroup (Fin 0), w = 1 := fun w ↦ by
        induction w using FreeGroup.induction_on with
        | one => rfl
        | of i => exact Fin.elim0 i
        | inv_of i _ => exact Fin.elim0 i
        | mul a b ha hb => rw [ha, hb, mul_one]
      rw [h1 x, h1 y]⟩
  let e : FreeByCyclic (FreeGroup (Fin 0)) Φ ≃* Multiplicative ℤ :=
    PaperLib.FreeByCyclic.mulEquivMultiplicativeIntOfSubsingleton Φ
  let S₀ : Set (Multiplicative ℤ) := {Multiplicative.ofAdd (1 : ℤ)}
  let S : Set (FreeByCyclic (FreeGroup (Fin 0)) Φ) := {e.symm (Multiplicative.ofAdd (1 : ℤ))}
  have hGen₀ : Subgroup.closure S₀ = ⊤ := by
    rw [eq_top_iff]; intro z _
    have hz : Multiplicative.ofAdd (1 : ℤ) ^ Multiplicative.toAdd z = z :=
      Multiplicative.toAdd.injective (by simp)
    rw [← hz]; exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton _)) _
  have hS_img : e.symm '' S₀ = S := by simp [S₀, S]
  have hGen : Subgroup.closure S = ⊤ := by
    rw [← hS_img]; change Subgroup.closure (e.symm.toMonoidHom '' S₀) = ⊤
    rw [← MonoidHom.map_closure, hGen₀, Subgroup.map_top_of_surjective _ e.symm.surjective]
  rw [Group.pairEndCount_eq_endCount_cosetSchreier ⊥ (Set.finite_singleton _) hGen,
    (SimpleGraph.cosetSchreierBotIsoRightCayley S).endCount_eq, ← hS_img,
    ← (e.symm.rightCayleyIso S₀).endCount_eq, SimpleGraph.endCount_rightCayley_int_singleton]

end OneEnded

/-! ### Section 2: Brinkmann's Hyperbolicity Megatheorem and Corollaries -/

section BrinkmannMegatheorem

/-- **Brinkmann's Hyperbolicity Theorem** (Brinkmann 2000, *Hyperbolic automorphisms of free
groups*, *Geom. Funct. Anal.* 10, 1071–1089, Theorem 1.2): for every finite rank $d \in \mathbb{N}$
and every atoroidal automorphism $\Phi \in \mathrm{Aut}(F_d)$ of `FreeGroup (Fin d)`, the
free-by-cyclic group `FreeByCyclic (FreeGroup (Fin d)) Φ` is word-hyperbolic. -/
megatheorem brinkmann_isWordHyperbolicGroup {d : ℕ} (Φ : MulAut (FreeGroup (Fin d)))
    (hΦ : PaperLib.MulAut.IsAtoroidal Φ) :
    TauCeti.IsWordHyperbolicGroup (FreeByCyclic (FreeGroup (Fin d)) Φ)

/-- **Outer-Automorphism Form of Brinkmann's Theorem**: for any atoroidal outer automorphism
$\varphi \in \mathrm{Out}(F_d)$ and any representative $\Phi \in \mathrm{Aut}(F_d)$ with
`MulAut.outAutMk (FreeGroup (Fin d)) Φ = φ`, the free-by-cyclic group
`FreeByCyclic (FreeGroup (Fin d)) Φ` is word-hyperbolic. -/
@[megatheorem_corollary]
theorem isWordHyperbolicGroup_of_outAut {d : ℕ} {φ : MulAut.OutAut (FreeGroup (Fin d))}
    (hφ : PaperLib.MulAut.OutAut.IsAtoroidal φ) {Φ : MulAut (FreeGroup (Fin d))}
    (hΦ : MulAut.outAutMk (FreeGroup (Fin d)) Φ = φ) :
    TauCeti.IsWordHyperbolicGroup (FreeByCyclic (FreeGroup (Fin d)) Φ) :=
  brinkmann_isWordHyperbolicGroup Φ ((PaperLib.MulAut.OutAut.isAtoroidal_outAutMk Φ).mp (hΦ ▸ hφ))

/-- **Non-Elementary Hyperbolicity of Atoroidal Free-by-Cyclic Groups ($d \ge 2$)**: for every
rank $d \ge 2$, every atoroidal $\Phi \in \mathrm{Aut}(F_d)$, and every finite symmetric generating
set $S$ of `FreeByCyclic (FreeGroup (Fin d)) Φ`, the Cayley word-metric space is non-elementarily
Gromov hyperbolic (`Metric.IsNonElementaryHyperbolic`). -/
@[megatheorem_corollary]
theorem isNonElementaryHyperbolic_of_isAtoroidal {d : ℕ} (hd : 2 ≤ d)
    {Φ : MulAut (FreeGroup (Fin d))} (hΦ : PaperLib.MulAut.IsAtoroidal Φ)
    {S : Set (FreeByCyclic (FreeGroup (Fin d)) Φ)} (hS : Group.IsFiniteSymmGenSet S) :
    @Metric.IsNonElementaryHyperbolic (FreeByCyclic (FreeGroup (Fin d)) Φ)
      hS.wordMetricSpace.toPseudoMetricSpace :=
  PaperLib.FreeByCyclic.isNonElementaryHyperbolic_of_isWordHyperbolicGroup hd Φ
    (brinkmann_isWordHyperbolicGroup Φ hΦ) hS

end BrinkmannMegatheorem

/-! ### Section 3: Unmarked Base Cases and Hypothesis-Sharpness Counterexamples -/

section BaseAndSharpness

/-- **Unconditional Low-Rank Base Case ($d \le 1$)**: for $d \le 1$, Brinkmann's implication
`PaperLib.MulAut.IsAtoroidal Φ →`
`TauCeti.IsWordHyperbolicGroup (FreeByCyclic (FreeGroup (Fin d)) Φ)` holds unconditionally under
standard Lean axioms (via `FreeByCyclic (FreeGroup (Fin 0)) Φ ≃* Multiplicative ℤ` at $d = 0$
and nonexistence of atoroidal automorphisms of `FreeGroup (Fin 1)` at $d = 1$). -/
theorem isWordHyperbolicGroup_of_le_one {d : ℕ} (hd : d ≤ 1)
    (Φ : MulAut (FreeGroup (Fin d))) (hΦ : PaperLib.MulAut.IsAtoroidal Φ) :
    TauCeti.IsWordHyperbolicGroup (FreeByCyclic (FreeGroup (Fin d)) Φ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · exact PaperLib.FreeByCyclic.isWordHyperbolicGroup_freeGroup_fin_zero Φ
  · obtain rfl : d = 1 := by omega
    exact (PaperLib.MulAut.not_isAtoroidal_freeGroup_fin_one Φ hΦ).elim

/-- **Hypothesis-Sharpness Counterexample (Dropping `PaperLib.MulAut.IsAtoroidal Φ`)**: for
every rank $d \ge 1$, the identity automorphism `1 : MulAut (FreeGroup (Fin d))` fails
`PaperLib.MulAut.IsAtoroidal`, and `FreeByCyclic (FreeGroup (Fin d)) 1` is not word-hyperbolic
(containing a quasi-isometrically embedded copy of $\mathbb{Z}^2$). -/
theorem not_isAtoroidal_and_not_isWordHyperbolicGroup_one {d : ℕ} (hd : 1 ≤ d) :
    ¬ PaperLib.MulAut.IsAtoroidal (1 : MulAut (FreeGroup (Fin d))) ∧
      ¬ TauCeti.IsWordHyperbolicGroup (FreeByCyclic (FreeGroup (Fin d)) 1) := by
  have _ : Infinite (FreeGroup (Fin d)) := infinite_freeGroup_of_one_le hd
  exact ⟨PaperLib.MulAut.not_isAtoroidal_one,
    PaperLib.FreeByCyclic.not_isWordHyperbolicGroup_freeGroup_one hd⟩

end BaseAndSharpness

end FreeByCyclic
