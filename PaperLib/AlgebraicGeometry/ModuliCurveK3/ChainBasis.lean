/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.LimitAspect

/-!
# Simultaneous Adapted Bases on Elliptic Chains

Building on the specialization interface in `LimitAspect`, this file constructs adapted bases for
finite-dimensional linear series on an elliptic chain:

* `AlgebraicGeometry.EllipticChainSpec.exists_adapted_basis_single`: single-component `T`-adic
  adapted basis `b` of `V ⊆ F` with `ordT i (b a) = 0` and `lead_i (b a)` linearly independent.
* `AlgebraicGeometry.EllipticChainSpec.exists_simultaneous_adapted_basis`: simultaneous
  `(i, j)`-adapted basis of `V ⊆ F` via maximizing `∑ a, ordT j (b a)`.
* `AlgebraicGeometry.EllipticChainSpec.exists_place_adapted_basis_E` and
  `exists_simultaneous_pq_basis_E`: `p`-adapted and Bruhat `(p, q)`-adapted bases on the elliptic
  curve `E / K`.
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

namespace EllipticChainSpec

section AdaptedBases

variable {K E F : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
  {hE : IsFunctionField K E} {p q : Place K E} {e g : ℕ}
  [Field F] [Algebra (LaurentSeries K) F] {hF : IsFunctionField (LaurentSeries K) F}

/-- **Single-component adapted basis**: for any finite-dimensional `L'`-subspace `V ⊆ F` and any
component `i : Fin g`, there exists an `L'`-basis `b` of `V` with `ordT i (b a) = 0`
for all `a` and `lead_i (b a)` `K`-linearly independent in `E`. -/
theorem exists_adapted_basis_single (S : EllipticChainSpec hE p q e g hF)
    (V : Submodule (LaurentSeries K) F) [FiniteDimensional (LaurentSeries K) V] (i : Fin g) :
    ∃ b : Module.Basis (Fin (Module.finrank (LaurentSeries K) V)) (LaurentSeries K) V,
      (∀ a, S.ordT i (b a : F) = 0) ∧
      LinearIndependent K (fun a ↦ S.lead i (b a : F)) := by
  classical
  -- Induction on `n = Module.finrank L' V`.
  suffices hgen : ∀ (n : ℕ) (W : Submodule (LaurentSeries K) F)
      [FiniteDimensional (LaurentSeries K) W],
      Module.finrank (LaurentSeries K) W = n →
      ∃ b : Fin n → W, LinearIndependent (LaurentSeries K) b ∧
        (∀ a, S.ordT i (b a : F) = 0) ∧ LinearIndependent K (fun a ↦ S.lead i (b a : F)) by
    obtain ⟨b, hli, hord0, hlead⟩ := hgen (Module.finrank (LaurentSeries K) V) V rfl
    have hsp : Submodule.span (LaurentSeries K) (Set.range b) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hli, Fintype.card_fin])
    exact ⟨Module.Basis.mk hli hsp.ge, by simpa using hord0, by simpa using hlead⟩
  intro n
  induction n with
  | zero =>
    intro W _ _
    exact ⟨Fin.elim0, linearIndependent_empty_type, fun a ↦ a.elim0,
      linearIndependent_empty_type⟩
  | succ n ih =>
    intro W _ hfin
    -- Pick a hyperplane `W₀ ≤ W` of dimension `n`, get its adapted basis `b₀`.
    -- a complementary vector `w` against `b₀` using `T`-adic reduction!
    let B := Module.finBasisOfFinrankEq (LaurentSeries K) W hfin
    let W₀ : Submodule (LaurentSeries K) F :=
      Submodule.span (LaurentSeries K) (Set.range fun j : Fin n ↦ (B j.castSucc : F))
    have hW₀_le : W₀ ≤ W :=
      Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (B j.castSucc).2)
    have hli₀ : LinearIndependent (LaurentSeries K) (fun j : Fin n ↦ (B j.castSucc : F)) :=
      (B.linearIndependent.comp Fin.castSucc (Fin.castSucc_injective n)).map'
        W.subtype (Submodule.ker_subtype W)
    have hfin₀ : Module.finrank (LaurentSeries K) W₀ = n := by
      rw [finrank_span_eq_card hli₀, Fintype.card_fin]
    have : FiniteDimensional (LaurentSeries K) W₀ :=
      FiniteDimensional.of_injective (Submodule.inclusion hW₀_le)
        (Submodule.inclusion_injective hW₀_le)
    obtain ⟨b₀, hb₀_li, hb₀_ord, hb₀_lead⟩ := ih W₀ hfin₀
    have hw_not : (B (Fin.last n) : F) ∉ W₀ := by
      intro hmem
      have hspan : B (Fin.last n) ∈ Submodule.span (LaurentSeries K)
          (Set.range fun j : Fin n ↦ B j.castSucc) := by
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem ⊢
        obtain ⟨c, hc⟩ := hmem
        exact ⟨c, Subtype.ext (by simpa using hc)⟩
      have hlin := B.linearIndependent
      rw [Submodule.mem_span_range_iff_exists_fun] at hspan
      obtain ⟨c, hc⟩ := hspan
      let d : Fin (n + 1) → LaurentSeries K := fun j ↦
        if h : j.1 < n then c ⟨j.1, h⟩ else -1
      have hsum0 : ∑ j : Fin (n + 1), d j • B j = 0 := by
        rw [Fin.sum_univ_castSucc]
        have h1 : ∑ j : Fin n, d j.castSucc • B j.castSucc =
            ∑ j : Fin n, c j • B j.castSucc :=
          Finset.sum_congr rfl fun j _ ↦ by simp [d, j.2]
        have h2 : d (Fin.last n) = -1 := by simp [d]
        rw [h1, h2, hc]; simp
      have hd0 := Fintype.linearIndependent_iff.mp hlin d hsum0 (Fin.last n)
      simp [d] at hd0
    let w₀ : F := (B (Fin.last n) : F)
    have hstep_cancel : ∀ x : F, x ≠ 0 →
        S.lead i x ∈ Submodule.span K (Set.range fun j : Fin n ↦ S.lead i (b₀ j : F)) →
        ∃ (cs : Fin n → K),
          let x' : F := x - ∑ j : Fin n,
            (HahnSeries.single (S.ordT i x) (cs j) : LaurentSeries K) • (b₀ j : F)
          x' = 0 ∨ S.ordT i x < S.ordT i x' := by
      intro x hx hmem
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨cs, hcs⟩ := hmem
      refine ⟨cs, ?_⟩
      dsimp only
      set x' : F := x - ∑ j : Fin n,
        (HahnSeries.single (S.ordT i x) (cs j) : LaurentSeries K) • (b₀ j : F)
      by_cases hx' : x' = 0
      · left; exact hx'
      · right
        have hcoeff_le : ∀ m : ℤ, m ≤ S.ordT i x → (S.eval i x').coeff m = 0 := by
          intro m hm
          have heval : S.eval i x' = S.eval i x - ∑ j : Fin n,
              laurentMap (algebraMap K E) (HahnSeries.single (S.ordT i x) (cs j)) *
                S.eval i (b₀ j : F) := by
            simp only [x', map_sub, map_sum, Algebra.smul_def, map_mul, S.eval_scalar]
          rw [heval, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
          have hterm : ∀ j : Fin n,
              (laurentMap (algebraMap K E) (HahnSeries.single (S.ordT i x) (cs j)) *
                S.eval i (b₀ j : F)).coeff m =
              algebraMap K E (cs j) * (S.eval i (b₀ j : F)).coeff (m - S.ordT i x) := by
            intro j
            have hsing : laurentMap (algebraMap K E) (HahnSeries.single (S.ordT i x) (cs j)) =
                HahnSeries.single (S.ordT i x) (algebraMap K E (cs j)) := by
              ext t; change algebraMap K E ((HahnSeries.single (S.ordT i x) (cs j)).coeff t) = _
              rw [HahnSeries.coeff_single, HahnSeries.coeff_single]
              split_ifs <;> simp
            rw [hsing, HahnSeries.coeff_single_mul]
          rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
          rcases lt_or_eq_of_le hm with hlt | rfl
          · rw [HahnSeries.coeff_eq_zero_of_lt_order hlt, zero_sub, neg_eq_zero]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hlt0 : m - S.ordT i x < S.ordT i (b₀ j : F) := by rw [hb₀_ord j]; omega
            rw [HahnSeries.coeff_eq_zero_of_lt_order hlt0, mul_zero]
          · rw [sub_self, sub_eq_zero]
            have h1 : (S.eval i x).coeff (S.ordT i x) = S.lead i x :=
              HahnSeries.leadingCoeff_eq.symm
            rw [h1, ← hcs]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have h2 : (S.eval i (b₀ j : F)).coeff 0 = S.lead i (b₀ j : F) := by
              rw [← hb₀_ord j]
              exact HahnSeries.leadingCoeff_eq.symm
            rw [h2, Algebra.smul_def]
        by_contra hnotlt; push Not at hnotlt
        exact HahnSeries.coeff_order_eq_zero.not.mpr (S.eval_ne_zero i hx')
          (hcoeff_le (S.ordT i x') hnotlt)
    have hex_w : ∃ c : Fin n → LaurentSeries K,
        let w : F := w₀ - ∑ j : Fin n, c j • (b₀ j : F)
        w ≠ 0 ∧
        S.lead i w ∉ Submodule.span K (Set.range fun j : Fin n ↦ S.lead i (b₀ j : F)) := by
      by_contra hno
      have hno' : ∀ c : Fin n → LaurentSeries K,
          w₀ - ∑ j : Fin n, c j • (b₀ j : F) ≠ 0 →
          S.lead i (w₀ - ∑ j : Fin n, c j • (b₀ j : F)) ∈
            Submodule.span K (Set.range fun j : Fin n ↦ S.lead i (b₀ j : F)) := fun c hx ↦
        by_contra fun hmem ↦ hno ⟨c, hx, hmem⟩
      let nextC : (Fin n → LaurentSeries K) → (Fin n → LaurentSeries K) := fun c ↦
        let x : F := w₀ - ∑ j : Fin n, c j • (b₀ j : F)
        if hx : x = 0 then c else
          let hmem := hno' c hx
          let cs := Classical.choose (hstep_cancel x hx hmem)
          fun j ↦ c j + HahnSeries.single (S.ordT i x) (cs j)
      let seqC : ℕ → (Fin n → LaurentSeries K) := Nat.rec (fun _ ↦ 0) fun _ c ↦ nextC c
      let seqX : ℕ → F := fun k ↦ w₀ - ∑ j : Fin n, seqC k j • (b₀ j : F)
      have hseqX_ne : ∀ k : ℕ, seqX k ≠ 0 := fun k h0 ↦ by
        apply hw_not
        have hw0_eq : w₀ = ∑ j : Fin n, seqC k j • (b₀ j : F) := sub_eq_zero.mp h0
        change w₀ ∈ W₀; rw [hw0_eq]
        exact Submodule.sum_mem W₀ fun j _ ↦ W₀.smul_mem _ (b₀ j).2
      have hseq_ord_lt : ∀ k : ℕ, S.ordT i (seqX k) < S.ordT i (seqX (k + 1)) := by
        intro k
        have hxk := hseqX_ne k
        have hspec := Classical.choose_spec (hstep_cancel (seqX k) hxk (hno' (seqC k) hxk))
        dsimp only at hspec
        have hnext_eq : seqX (k + 1) = seqX k - ∑ j : Fin n,
            (HahnSeries.single (S.ordT i (seqX k))
              (Classical.choose (hstep_cancel (seqX k) hxk (hno' (seqC k) hxk)) j) :
              LaurentSeries K) • (b₀ j : F) := by
          dsimp only [seqX, seqC, nextC]
          split_ifs with h0
          · exact absurd h0 hxk
          · simp only [add_smul, Finset.sum_add_distrib]; abel
        rw [← hnext_eq] at hspec
        exact hspec.resolve_left (hseqX_ne (k + 1))
      have hord_mono : ∀ k₁ k₂ : ℕ, k₁ < k₂ →
          S.ordT i (seqX k₁) < S.ordT i (seqX k₂) := by
        intro k₁ k₂ hlt
        induction k₂ with
        | zero => omega
        | succ k₂ ih₂ =>
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | rfl
          · exact lt_trans (ih₂ h1) (hseq_ord_lt k₂)
          · exact hseq_ord_lt k₁
      have hord_ge : ∀ k : ℕ, S.ordT i (seqX 0) + (k : ℤ) ≤ S.ordT i (seqX k) := by
        intro k; induction k with
        | zero => simp
        | succ k ihk => have := hseq_ord_lt k; push_cast; omega
      let m0 : ℤ := S.ordT i (seqX 0)
      let cLim : Fin n → LaurentSeries K := fun j ↦
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.mk fun t ↦
          (seqC (t + 1) j).coeff (m0 + (t : ℤ))) * HahnSeries.single m0 (1 : K)
      have hc_stab : ∀ (j : Fin n) (k : ℕ) (t : ℤ), t < S.ordT i (seqX k) →
          (seqC k j).coeff t = (seqC (k + 1) j).coeff t := by
        intro j k t ht
        change (seqC k j).coeff t = (nextC (seqC k) j).coeff t
        dsimp only [nextC]
        split_ifs with h0
        · exact absurd h0 (hseqX_ne k)
        · dsimp only [seqX] at ht
          simp only [HahnSeries.coeff_add, HahnSeries.coeff_single, ne_of_lt ht,
            ↓reduceIte, add_zero]
      have hc_stab_ge : ∀ (j : Fin n) (k₁ k₂ : ℕ), k₁ ≤ k₂ →
          ∀ t : ℤ, t < S.ordT i (seqX k₁) →
          (seqC k₁ j).coeff t = (seqC k₂ j).coeff t := by
        intro j k₁ k₂ hle t ht
        induction k₂ with
        | zero =>
          have hk0 : k₁ = 0 := by omega
          subst k₁; rfl
        | succ k₂ ih₂ =>
          rcases Nat.le_succ_iff.mp hle with h1 | rfl
          · exact (ih₂ h1).trans (hc_stab j k₂ t (lt_of_lt_of_le ht
              (by rcases lt_or_eq_of_le h1 with hlt | rfl
                  · exact (hord_mono k₁ k₂ hlt).le
                  · exact le_rfl)))
          · rfl
      have hc_zero_lt : ∀ (j : Fin n) (k : ℕ) (t : ℤ), t < m0 → (seqC k j).coeff t = 0 := by
        intro j k t ht
        induction k with
        | zero => simp [seqC]
        | succ k ihk =>
          have hlt_k : t < S.ordT i (seqX k) := lt_of_lt_of_le ht (by linarith [hord_ge k])
          rw [← hc_stab j k t hlt_k]; exact ihk
      have hcLim_coeff : ∀ (j : Fin n) (t : ℤ),
          (cLim j).coeff t =
            if t < m0 then 0 else (seqC ((t - m0).toNat + 1) j).coeff t := by
        intro j t
        simp only [cLim, mul_comm _ (HahnSeries.single m0 (1 : K)), HahnSeries.coeff_single_mul,
          one_mul]
        by_cases hlt : t < m0
        · simp only [hlt, ↓reduceIte]
          exact ofPowerSeries_coeff_of_neg _ (by omega)
        · simp only [hlt, ↓reduceIte]
          have hnn : 0 ≤ t - m0 := by omega
          have heq : t - m0 = (((t - m0).toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hnn).symm
          conv_lhs => rw [heq]
          rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
          have hadd : m0 + ((t - m0).toNat : ℤ) = t := by omega
          rw [hadd]
      have heval0 : S.eval i (w₀ - ∑ j : Fin n, cLim j • (b₀ j : F)) = 0 := by
        ext t
        rw [HahnSeries.coeff_zero]
        let K0 : ℕ := (t - m0 + 1).toNat + 1
        have ht_lt : t < S.ordT i (seqX K0) := by
          have := hord_ge K0; dsimp only [K0, m0] at *; omega
        have hdiff_coeff : ∀ j : Fin n,
            (laurentMap (algebraMap K E) (cLim j - seqC K0 j) * S.eval i (b₀ j : F)).coeff t =
              0 := by
          intro j
          by_cases hcj : cLim j - seqC K0 j = 0
          · simp [hcj]
          · have hord_diff : S.ordT i (seqX K0) ≤ (cLim j - seqC K0 j).order := by
              by_contra hlt; push Not at hlt
              set s := (cLim j - seqC K0 j).order
              have hs_ne : (cLim j - seqC K0 j).coeff s ≠ 0 :=
                HahnSeries.coeff_order_eq_zero.not.mpr hcj
              rw [HahnSeries.coeff_sub, hcLim_coeff j s] at hs_ne
              by_cases hsm0 : s < m0
              · simp only [hsm0, ↓reduceIte, hc_zero_lt j K0 s hsm0, sub_zero] at hs_ne
                exact hs_ne rfl
              · simp only [hsm0, ↓reduceIte] at hs_ne
                set r : ℕ := (s - m0).toNat + 1
                have hs_lt_r : s < S.ordT i (seqX r) := by
                  have := hord_ge r; dsimp only [r, m0] at *; omega
                rcases le_total r K0 with hrK | hKr
                · rw [hc_stab_ge j r K0 hrK s hs_lt_r, sub_self] at hs_ne; exact hs_ne rfl
                · rw [← hc_stab_ge j K0 r hKr s hlt, sub_self] at hs_ne; exact hs_ne rfl
            have hne_b : (b₀ j : F) ≠ 0 := fun h0 ↦ hb₀_lead.ne_zero j (by simp [h0])
            have hord_prod : S.ordT i (seqX K0) ≤
                (laurentMap (algebraMap K E) (cLim j - seqC K0 j) *
                  S.eval i (b₀ j : F)).order := by
              have h1 := S.ordT_smul i hcj hne_b
              simp only [ordT_def, Algebra.smul_def, map_mul, S.eval_scalar] at h1
              have hordj : (S.eval i (b₀ j : F)).order = 0 := hb₀_ord j
              rw [h1, hordj, add_zero]; exact hord_diff
            exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le ht_lt hord_prod)
        have hdecomp : S.eval i (w₀ - ∑ j : Fin n, cLim j • (b₀ j : F)) =
            S.eval i (seqX K0) - ∑ j : Fin n,
              laurentMap (algebraMap K E) (cLim j - seqC K0 j) * S.eval i (b₀ j : F) := by
          have hF : w₀ - ∑ j : Fin n, cLim j • (b₀ j : F) =
              seqX K0 - ∑ j : Fin n, (cLim j - seqC K0 j) • (b₀ j : F) := by
            simp only [seqX, sub_smul, Finset.sum_sub_distrib]; abel
          rw [hF, map_sub, map_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ by
            rw [Algebra.smul_def, map_mul, S.eval_scalar]
        rw [hdecomp, HahnSeries.coeff_sub, HahnSeries.coeff_sum,
          HahnSeries.coeff_eq_zero_of_lt_order ht_lt,
          Finset.sum_eq_zero fun j _ ↦ hdiff_coeff j, sub_zero]
      have hw0_in : w₀ = ∑ j : Fin n, cLim j • (b₀ j : F) :=
        sub_eq_zero.mp ((S.eval i).injective (heval0.trans (map_zero _).symm))
      apply hw_not; change w₀ ∈ W₀; rw [hw0_in]
      exact Submodule.sum_mem W₀ fun j _ ↦ W₀.smul_mem _ (b₀ j).2
    obtain ⟨c, hw_ne, hw_notmem⟩ := hex_w
    set w : F := w₀ - ∑ j : Fin n, c j • (b₀ j : F)
    have hw_inW : w ∈ W := W.sub_mem (B (Fin.last n)).2
      (Submodule.sum_mem W fun j _ ↦ W.smul_mem _ (hW₀_le (b₀ j).2))
    let uS : LaurentSeries K := HahnSeries.single (-S.ordT i w) (1 : K)
    have huS_ne : uS ≠ 0 := by
      intro h0
      have := congrArg (fun f : LaurentSeries K ↦ f.coeff (-S.ordT i w)) h0
      simp [uS] at this
    let wNorm : W := uS • ⟨w, hw_inW⟩
    have hwNorm_ord : S.ordT i (wNorm : F) = 0 := by
      change S.ordT i (uS • w) = 0
      rw [S.ordT_smul i huS_ne hw_ne, HahnSeries.order_single one_ne_zero]; omega
    have hwNorm_lead : S.lead i (wNorm : F) = S.lead i w := by
      change S.lead i (uS • w) = S.lead i w
      rw [S.lead_smul i huS_ne w, HahnSeries.leadingCoeff_eq,
        HahnSeries.order_single one_ne_zero, HahnSeries.coeff_single_same, map_one, one_mul]
    let b : Fin (n + 1) → W :=
      Fin.snoc (fun j : Fin n ↦ ⟨(b₀ j : F), hW₀_le (b₀ j).2⟩) wNorm
    have hb_ord : ∀ a : Fin (n + 1), S.ordT i (b a : F) = 0 := by
      intro a; refine Fin.lastCases ?_ ?_ a
      · simpa [b] using hwNorm_ord
      · intro j; simpa [b] using hb₀_ord j
    have hb_lead : LinearIndependent K (fun a : Fin (n + 1) ↦ S.lead i (b a : F)) := by
      rw [Fintype.linearIndependent_iff]
      intro μ hμ
      rw [Fin.sum_univ_castSucc] at hμ
      have hlast : μ (Fin.last n) = 0 := by
        by_contra hne
        apply hw_notmem
        rw [← hwNorm_lead]
        have h1 : μ (Fin.last n) • S.lead i (wNorm : F) =
            -(∑ j : Fin n, μ j.castSucc • S.lead i (b₀ j : F)) := by
          have : (∑ j : Fin n, μ j.castSucc • S.lead i (b₀ j : F)) +
              μ (Fin.last n) • S.lead i (wNorm : F) = 0 := by simpa [b] using hμ
          exact eq_neg_of_add_eq_zero_right this
        have h2 : S.lead i (wNorm : F) =
            ∑ j : Fin n, (-(μ (Fin.last n))⁻¹ * μ j.castSucc) • S.lead i (b₀ j : F) := by
          calc S.lead i (wNorm : F)
              = (μ (Fin.last n))⁻¹ • (μ (Fin.last n) • S.lead i (wNorm : F)) := by
                rw [inv_smul_smul₀ hne]
            _ = (μ (Fin.last n))⁻¹ •
                -(∑ j : Fin n, μ j.castSucc • S.lead i (b₀ j : F)) := by
                rw [h1]
            _ = _ := by
                rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, neg_mul, neg_smul]
        rw [h2]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hrest : ∑ j : Fin n, μ j.castSucc • S.lead i (b₀ j : F) = 0 := by
        simpa [b, hlast] using hμ
      have hμ0 := Fintype.linearIndependent_iff.mp hb₀_lead (fun j ↦ μ j.castSucc) hrest
      intro a; refine Fin.lastCases hlast (fun j ↦ hμ0 j) a
    have hb_li : LinearIndependent (LaurentSeries K) b := by
      rw [Fintype.linearIndependent_iff]
      intro d hd
      by_contra hnot0
      have hex_ne : ∃ a : Fin (n + 1), d a ≠ 0 := by
        by_contra hall; push Not at hall; exact hnot0 hall
      -- Let `m := min_{d a ≠ 0} (d a).order`! The `T^m`-coefficient of `eval i (∑ d a • b a)`
      -- is a nontrivial `K`-linear combination of `lead_i (b a)`, contradicting `hb_lead`!
      let supp := Finset.univ.filter fun a : Fin (n + 1) ↦ d a ≠ 0
      have hsupp_ne : supp.Nonempty := by
        obtain ⟨a, ha⟩ := hex_ne
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
      let m : ℤ := supp.inf' hsupp_ne fun a ↦ (d a).order
      have hm_le : ∀ a : Fin (n + 1), d a ≠ 0 → m ≤ (d a).order := fun a ha ↦
        Finset.inf'_le (fun a' ↦ (d a').order) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
      obtain ⟨a₀, ha₀_mem, ha₀_eq⟩ :=
        Finset.exists_mem_eq_inf' hsupp_ne (fun a ↦ (d a).order)
      have ha₀_ne : d a₀ ≠ 0 := (Finset.mem_filter.mp ha₀_mem).2
      let μ : Fin (n + 1) → K := fun a ↦ (d a).coeff m
      have hμ_ne : μ a₀ ≠ 0 := by
        dsimp only [μ, m]; rw [ha₀_eq]; exact HahnSeries.coeff_order_eq_zero.not.mpr ha₀_ne
      have hsum_lead : ∑ a : Fin (n + 1), μ a • S.lead i (b a : F) = 0 := by
        have hzero : (S.eval i (∑ a : Fin (n + 1), d a • (b a : F))).coeff m = 0 := by
          have hval : ∑ a : Fin (n + 1), d a • (b a : F) = 0 := by
            have := congrArg Subtype.val hd
            simpa [Submodule.coe_sum] using this
          rw [hval, map_zero, HahnSeries.coeff_zero]
        rw [map_sum, HahnSeries.coeff_sum] at hzero
        rw [← hzero]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, S.eval_scalar]
        by_cases hda : d a = 0
        · simp [μ, hda]
        · have hbne : (b a : F) ≠ 0 := fun h0 ↦ hb_lead.ne_zero a (by simp [h0])
          by_cases hmeq : (d a).order = m
          · have hprod_ord :
                (laurentMap (algebraMap K E) (d a) * S.eval i (b a : F)).order = m := by
              have h1 := S.ordT_smul i hda hbne
              simp only [ordT_def, Algebra.smul_def, map_mul, S.eval_scalar] at h1
              have horda : (S.eval i (b a : F)).order = 0 := hb_ord a
              rw [h1, hmeq, horda, add_zero]
            rw [← hprod_ord, ← HahnSeries.leadingCoeff_eq]
            have hlead_mul := S.lead_smul i hda (b a : F)
            simp only [lead_def, Algebra.smul_def, map_mul, S.eval_scalar] at hlead_mul
            rw [hlead_mul, HahnSeries.leadingCoeff_eq, hmeq]; rfl
          · have hlt : m < (d a).order := lt_of_le_of_ne (hm_le a hda) (Ne.symm hmeq)
            have hμa : μ a = 0 := HahnSeries.coeff_eq_zero_of_lt_order hlt
            have hprod_ord :
                m < (laurentMap (algebraMap K E) (d a) * S.eval i (b a : F)).order := by
              have h1 := S.ordT_smul i hda hbne
              simp only [ordT_def, Algebra.smul_def, map_mul, S.eval_scalar] at h1
              have horda : (S.eval i (b a : F)).order = 0 := hb_ord a
              rw [h1, horda, add_zero]; exact hlt
            rw [hμa, map_zero, zero_mul, HahnSeries.coeff_eq_zero_of_lt_order hprod_ord]
      exact hμ_ne (Fintype.linearIndependent_iff.mp hb_lead μ hsum_lead a₀)
    exact ⟨b, hb_li, hb_ord, hb_lead⟩

/-- Every nonzero element `x ∈ V` has `ordT i x` equal to the minimum of `(c a).order` in an
`i`-adapted basis `b` of `V`. -/
theorem ordT_eq_inf_of_adapted (S : EllipticChainSpec hE p q e g hF)
    {V : Submodule (LaurentSeries K) F} {n : ℕ}
    {b : Module.Basis (Fin n) (LaurentSeries K) V} {i : Fin g}
    (hord : ∀ a, S.ordT i (b a : F) = 0)
    (hlead : LinearIndependent K (fun a ↦ S.lead i (b a : F)))
    {x : V} (hx : (x : F) ≠ 0) :
    ∀ a : Fin n, b.repr x a ≠ 0 → S.ordT i (x : F) ≤ (b.repr x a).order := by
  classical
  let d := b.repr x
  let supp := Finset.univ.filter fun a : Fin n ↦ d a ≠ 0
  have hsupp_ne : supp.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hd0 : d = 0 := Finsupp.ext fun a ↦ by
      by_contra hne
      have hmem : a ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩
      rw [hemp] at hmem; exact Finset.notMem_empty a hmem
    apply hx
    have : x = 0 := b.repr.injective (hd0.trans (map_zero _).symm)
    rw [this]; rfl
  let m : ℤ := supp.inf' hsupp_ne fun a ↦ (d a).order
  have hm_le : ∀ a : Fin n, d a ≠ 0 → m ≤ (d a).order := fun a ha ↦
    Finset.inf'_le (fun a' ↦ (d a').order) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
  obtain ⟨a₀, ha₀_mem, ha₀_eq⟩ :=
    Finset.exists_mem_eq_inf' hsupp_ne (fun a ↦ (d a).order)
  have ha₀_ne : d a₀ ≠ 0 := (Finset.mem_filter.mp ha₀_mem).2
  have hx_eq : (x : F) = ∑ a : Fin n, d a • (b a : F) := by
    have h1 := congrArg Subtype.val (b.sum_repr x)
    rw [Submodule.coe_sum] at h1; exact h1.symm
  have hcoeff_m : (S.eval i (x : F)).coeff m =
      ∑ a : Fin n, (d a).coeff m • S.lead i (b a : F) := by
    rw [hx_eq, map_sum, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Algebra.smul_def, map_mul, S.eval_scalar]
    by_cases hda : d a = 0
    · simp [hda]
    · have hbne : (b a : F) ≠ 0 := fun h0 ↦ hlead.ne_zero a (by simp [h0])
      by_cases hmeq : (d a).order = m
      · have hprod_ord : (laurentMap (algebraMap K E) (d a) * S.eval i (b a : F)).order = m := by
          have h1 := S.ordT_smul i hda hbne
          simp only [ordT_def, Algebra.smul_def, map_mul, S.eval_scalar] at h1
          have horda : (S.eval i (b a : F)).order = 0 := hord a
          rw [h1, hmeq, horda, add_zero]
        rw [← hprod_ord, ← HahnSeries.leadingCoeff_eq]
        have hlead_mul := S.lead_smul i hda (b a : F)
        simp only [lead_def, Algebra.smul_def, map_mul, S.eval_scalar] at hlead_mul
        rw [hlead_mul, HahnSeries.leadingCoeff_eq, hmeq, hprod_ord, Algebra.smul_def]; rfl
      · have hlt : m < (d a).order := lt_of_le_of_ne (hm_le a hda) (Ne.symm hmeq)
        have hprod_ord : m < (laurentMap (algebraMap K E) (d a) * S.eval i (b a : F)).order := by
          have h1 := S.ordT_smul i hda hbne
          simp only [ordT_def, Algebra.smul_def, map_mul, S.eval_scalar] at h1
          have horda : (S.eval i (b a : F)).order = 0 := hord a
          rw [h1, horda, add_zero]; exact hlt
        rw [HahnSeries.coeff_eq_zero_of_lt_order hlt, zero_smul,
          HahnSeries.coeff_eq_zero_of_lt_order hprod_ord]
  have hcm_ne : (S.eval i (x : F)).coeff m ≠ 0 := by
    rw [hcoeff_m]
    intro h0
    have ha₀_0 := Fintype.linearIndependent_iff.mp hlead (fun a ↦ (d a).coeff m) h0 a₀
    dsimp only [m] at ha₀_0; rw [ha₀_eq] at ha₀_0
    exact HahnSeries.coeff_order_eq_zero.not.mpr ha₀_ne ha₀_0
  have hord_le : S.ordT i (x : F) ≤ m := HahnSeries.order_le_of_coeff_ne_zero hcm_ne
  intro a ha
  exact le_trans hord_le (hm_le a ha)

/-- For any finite-dimensional `L'`-subspace `V ⊆ F` and any two components `i, j : Fin g`,
`ordT j x - ordT i x` is bounded above on `V \ {0}`! -/
theorem ordT_sub_bddAbove (S : EllipticChainSpec hE p q e g hF)
    (V : Submodule (LaurentSeries K) F) [FiniteDimensional (LaurentSeries K) V] (i j : Fin g) :
    ∃ B : ℤ, ∀ x : V, (x : F) ≠ 0 → S.ordT j (x : F) - S.ordT i (x : F) ≤ B := by
  classical
  obtain ⟨b, hb_ord, hb_lead⟩ := S.exists_adapted_basis_single V j
  by_cases hdim : Module.finrank (LaurentSeries K) V = 0
  · refine ⟨0, fun x hx ↦ ?_⟩
    exfalso
    have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hdim
    have hx0 : x = 0 := Subtype.ext (hbot ▸ x.2)
    exact hx (by rw [hx0]; rfl)
  · have hne : (Finset.univ : Finset (Fin (Module.finrank (LaurentSeries K) V))).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hdim⟩, Finset.mem_univ _⟩
    let m0 : ℤ := Finset.univ.inf' hne fun a ↦ S.ordT i (b a : F)
    refine ⟨-m0, fun x hx ↦ ?_⟩
    have hx_eq : (x : F) = ∑ a, b.repr x a • (b a : F) := by
      have h1 := congrArg Subtype.val (b.sum_repr x)
      rw [Submodule.coe_sum] at h1; exact h1.symm
    have hcoeff_lt : ∀ t : ℤ, t < S.ordT j (x : F) + m0 → (S.eval i (x : F)).coeff t = 0 := by
      intro t ht
      rw [hx_eq, map_sum, HahnSeries.coeff_sum]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [Algebra.smul_def, map_mul, S.eval_scalar]
      by_cases hda : b.repr x a = 0
      · simp [hda]
      · have hbne : (b a : F) ≠ 0 := fun h0 ↦ hb_lead.ne_zero a (by simp [h0])
        have hda_ge : S.ordT j (x : F) ≤ (b.repr x a).order :=
          S.ordT_eq_inf_of_adapted hb_ord hb_lead hx a hda
        have hm0_le : m0 ≤ (S.eval i (b a : F)).order := Finset.inf'_le _ (Finset.mem_univ a)
        have hord_term : S.ordT j (x : F) + m0 ≤
            (laurentMap (algebraMap K E) (b.repr x a) * S.eval i (b a : F)).order := by
          have h1 := S.ordT_smul i hda hbne
          simp only [ordT_def, Algebra.smul_def, map_mul, S.eval_scalar] at h1
          rw [h1]; omega
        exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le ht hord_term)
    have hge : S.ordT j (x : F) + m0 ≤ S.ordT i (x : F) := by
      by_contra hlt; push Not at hlt
      exact HahnSeries.coeff_order_eq_zero.not.mpr (S.eval_ne_zero i hx) (hcoeff_lt _ hlt)
    linarith

/-- **Simultaneous two-component adapted basis**: for any finite-dimensional `L'`-subspace `V ⊆ F`
and any two components `i, j : Fin g`, there exists an `L'`-basis `b` of `V` that is adapted to
`i` (`ordT i (b a) = 0`, `lead_i (b a)` `K`-linearly independent) AND has `lead_j (b a)` ALSO
`K`-linearly independent in `E`! (Proved by maximizing `∑ a, ordT j (b a)`.) -/
theorem exists_simultaneous_adapted_basis (S : EllipticChainSpec hE p q e g hF)
    (V : Submodule (LaurentSeries K) F) [FiniteDimensional (LaurentSeries K) V] (i j : Fin g) :
    ∃ b : Module.Basis (Fin (Module.finrank (LaurentSeries K) V)) (LaurentSeries K) V,
      (∀ a, S.ordT i (b a : F) = 0) ∧
      LinearIndependent K (fun a ↦ S.lead i (b a : F)) ∧
      LinearIndependent K (fun a ↦ S.lead j (b a : F)) := by
  classical
  let n := Module.finrank (LaurentSeries K) V
  obtain ⟨B, hB⟩ := S.ordT_sub_bddAbove V i j
  -- Every `i`-adapted basis `b` has `∑ a, ordT j (b a) ≤ n * B`!
  have hsum_le : ∀ (b : Module.Basis (Fin n) (LaurentSeries K) V),
      (∀ a, S.ordT i (b a : F) = 0) →
      (∑ a : Fin n, S.ordT j (b a : F)) ≤ (n : ℤ) * B := by
    intro b hord
    calc ∑ a : Fin n, S.ordT j (b a : F)
        ≤ ∑ _a : Fin n, B := Finset.sum_le_sum fun a _ ↦ by
          have hbne : (b a : F) ≠ 0 := fun h0 ↦ b.ne_zero a (Subtype.ext h0)
          have := hB (b a) hbne; rw [hord a, sub_zero] at this; exact this
      _ = (n : ℤ) * B := by simp
  -- Well-founded induction on the nonnegative slack `(n * B - ∑ a, ordT j (b a)).toNat`!
  suffices hrec : ∀ (k : ℕ) (b : Module.Basis (Fin n) (LaurentSeries K) V),
      (∀ a, S.ordT i (b a : F) = 0) →
      LinearIndependent K (fun a ↦ S.lead i (b a : F)) →
      ((n : ℤ) * B - ∑ a : Fin n, S.ordT j (b a : F)).toNat ≤ k →
      ∃ b' : Module.Basis (Fin n) (LaurentSeries K) V,
        (∀ a, S.ordT i (b' a : F) = 0) ∧
        LinearIndependent K (fun a ↦ S.lead i (b' a : F)) ∧
        LinearIndependent K (fun a ↦ S.lead j (b' a : F)) by
    obtain ⟨b₀, hord₀, hlead₀⟩ := S.exists_adapted_basis_single V i
    exact hrec _ b₀ hord₀ hlead₀ le_rfl
  intro k
  induction k with
  | zero =>
    intro b hord hlead hslack
    -- Slack = 0 means `∑ ordT j (b a) = n * B`.
    refine ⟨b, hord, hlead, ?_⟩
    by_contra hdep
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨cs, hsum0, a₁, ha₁⟩ := hdep
    let supp := Finset.univ.filter fun a : Fin n ↦ cs a ≠ 0
    have hsupp_ne : supp.Nonempty :=
      ⟨a₁, Finset.mem_filter.mpr ⟨Finset.mem_univ a₁, ha₁⟩⟩
    obtain ⟨a₀, ha₀_mem, ha₀_max⟩ :=
      Finset.exists_mem_eq_sup' hsupp_ne (fun a ↦ S.ordT j (b a : F))
    have ha₀_ne : cs a₀ ≠ 0 := (Finset.mem_filter.mp ha₀_mem).2
    have ha₀_ge : ∀ a : Fin n, cs a ≠ 0 →
        S.ordT j (b a : F) ≤ S.ordT j (b a₀ : F) := fun a ha ↦ by
      rw [← ha₀_max]; exact Finset.le_sup' (fun a' ↦ S.ordT j (b a' : F))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
    let coeffA : Fin n → LaurentSeries K := fun a ↦
      if cs a = 0 then 0 else
        HahnSeries.single (S.ordT j (b a₀ : F) - S.ordT j (b a : F)) (cs a / cs a₀)
    have hcoeffA_a0 : coeffA a₀ = 1 := by
      simp [coeffA, ha₀_ne]
    let v' : V := ∑ a : Fin n, coeffA a • b a
    have hv'_ne : (v' : F) ≠ 0 := by
      intro h0
      have hv'0 : v' = 0 := Subtype.ext h0
      have h1 := Fintype.linearIndependent_iff.mp b.linearIndependent coeffA hv'0 a₀
      rw [hcoeffA_a0] at h1; exact one_ne_zero h1
    have hv'_ord_i : S.ordT i (v' : F) = 0 := by
      have hle0 : ∀ a : Fin n, coeffA a ≠ 0 → 0 ≤ (coeffA a).order := by
        intro a ha
        have hcsa : cs a ≠ 0 := fun h0 ↦ ha (by simp [coeffA, h0])
        simp only [coeffA, hcsa, ↓reduceIte, HahnSeries.order_single (div_ne_zero hcsa ha₀_ne)]
        linarith [ha₀_ge a hcsa]
      have hmin_ge : S.ordT i (v' : F) ≤ 0 := by
        have h1 := S.ordT_eq_inf_of_adapted hord hlead hv'_ne a₀
        have hrepr : b.repr v' a₀ = 1 := by
          simp [v', map_sum, hcoeffA_a0, Finsupp.single_apply]
        rw [hrepr] at h1
        simpa using h1 one_ne_zero
      have h0_le : 0 ≤ S.ordT i (v' : F) := by
        by_contra hlt; push Not at hlt
        have hc0 : (S.eval i (v' : F)).coeff (S.ordT i (v' : F)) = 0 := by
          have hv'F : (v' : F) = ∑ a : Fin n, coeffA a • (b a : F) := by
            simp [v']
          rw [hv'F, map_sum, HahnSeries.coeff_sum]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          rw [Algebra.smul_def, map_mul, S.eval_scalar]
          by_cases hca : coeffA a = 0
          · simp [hca]
          · have hbne : (b a : F) ≠ 0 := fun h0 ↦ b.ne_zero a (Subtype.ext h0)
            have h1 := S.ordT_smul i hca hbne
            simp only [ordT_def, Algebra.smul_def, map_mul, S.eval_scalar] at h1
            have hord_nn : 0 ≤
                (laurentMap (algebraMap K E) (coeffA a) * S.eval i (b a : F)).order := by
              have horda : (S.eval i (b a : F)).order = 0 := hord a
              rw [h1, horda, add_zero]; exact hle0 a hca
            have hlt' : S.ordT i (v' : F) <
                (laurentMap (algebraMap K E) (coeffA a) * S.eval i (b a : F)).order :=
              lt_of_lt_of_le hlt hord_nn
            rw [← hv'F]; exact HahnSeries.coeff_eq_zero_of_lt_order hlt'
        exact HahnSeries.coeff_order_eq_zero.not.mpr (S.eval_ne_zero i hv'_ne) hc0
      omega
    have hv'_ord_j : S.ordT j (b a₀ : F) < S.ordT j (v' : F) := by
      have hcoeff_le : ∀ t : ℤ, t ≤ S.ordT j (b a₀ : F) →
          (S.eval j (v' : F)).coeff t = 0 := by
        intro t ht
        have hv'F : (v' : F) = ∑ a : Fin n, coeffA a • (b a : F) := by
          simp [v']
        rw [hv'F, map_sum, HahnSeries.coeff_sum]
        have hterm : ∀ a : Fin n,
            (S.eval j (coeffA a • (b a : F))).coeff t =
            if cs a = 0 then 0 else
              algebraMap K E (cs a / cs a₀) *
                (S.eval j (b a : F)).coeff (t - (S.ordT j (b a₀ : F) - S.ordT j (b a : F))) := by
          intro a
          by_cases hcsa : cs a = 0
          · simp [coeffA, hcsa]
          · simp only [coeffA, hcsa, ↓reduceIte, Algebra.smul_def, map_mul, S.eval_scalar]
            have hsing : laurentMap (algebraMap K E)
                (HahnSeries.single (S.ordT j (b a₀ : F) - S.ordT j (b a : F)) (cs a / cs a₀)) =
                HahnSeries.single (S.ordT j (b a₀ : F) - S.ordT j (b a : F))
                  (algebraMap K E (cs a / cs a₀)) := by
              ext s; change algebraMap K E ((HahnSeries.single _ _).coeff s) = _
              rw [HahnSeries.coeff_single, HahnSeries.coeff_single]; split_ifs <;> simp
            rw [hsing, HahnSeries.coeff_single_mul]
        rw [Finset.sum_congr rfl fun a _ ↦ hterm a]
        rcases lt_or_eq_of_le ht with hlt | rfl
        · refine Finset.sum_eq_zero fun a _ ↦ ?_
          split_ifs
          · rfl
          · have hlt' : t - (S.ordT j (b a₀ : F) - S.ordT j (b a : F)) <
                (S.eval j (b a : F)).order := by
              simp only [ordT_def] at hlt ⊢; omega
            rw [HahnSeries.coeff_eq_zero_of_lt_order hlt', mul_zero]
        · have hsum_lead : ∑ a : Fin n,
              (if cs a = 0 then 0 else algebraMap K E (cs a / cs a₀) *
                (S.eval j (b a : F)).coeff
                  (S.ordT j (b a₀ : F) - (S.ordT j (b a₀ : F) - S.ordT j (b a : F)))) =
              algebraMap K E (cs a₀)⁻¹ * ∑ a : Fin n, cs a • S.lead j (b a : F) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases hcsa : cs a = 0
            · simp [hcsa]
            · simp only [hcsa, ↓reduceIte, sub_sub_cancel]
              have hlc : (S.eval j (b a : F)).coeff (S.ordT j (b a : F)) = S.lead j (b a : F) :=
                HahnSeries.leadingCoeff_eq.symm
              rw [hlc, div_eq_mul_inv, map_mul, Algebra.smul_def]; ring
          rw [hsum_lead, hsum0, mul_zero]
      by_contra hnotlt; push Not at hnotlt
      exact HahnSeries.coeff_order_eq_zero.not.mpr (S.eval_ne_zero j hv'_ne) (hcoeff_le _ hnotlt)
    -- `v'` would strictly increase `∑ ordT j`, contradiction.
    have hv'_bound := hB v' hv'_ne
    rw [hv'_ord_i, sub_zero] at hv'_bound
    have hsum_eq : ∑ a : Fin n, S.ordT j (b a : F) = (n : ℤ) * B := by
      have := hsum_le b hord; omega
    have hba₀_eq : S.ordT j (b a₀ : F) = B := by
      have hle_all : ∀ a : Fin n, S.ordT j (b a : F) ≤ B := fun a ↦ by
        have hbne : (b a : F) ≠ 0 := fun h0 ↦ b.ne_zero a (Subtype.ext h0)
        have := hB (b a) hbne; rw [hord a, sub_zero] at this; exact this
      by_contra hne
      have hlt : S.ordT j (b a₀ : F) < B := lt_of_le_of_ne (hle_all a₀) hne
      have hstrict : (∑ a : Fin n, S.ordT j (b a : F)) < ∑ _a : Fin n, B :=
        Finset.sum_lt_sum (fun a _ ↦ hle_all a) ⟨a₀, Finset.mem_univ a₀, hlt⟩
      simp at hstrict; omega
    omega
  | succ k ih =>
    intro b hord hlead hslack
    by_cases hlj : LinearIndependent K (fun a ↦ S.lead j (b a : F))
    · exact ⟨b, hord, hlead, hlj⟩
    · -- Perform the `a₀`-replacement to increase `∑ ordT j` by at least `1`.
      -- slack by at least `1`, and invoke `ih`!
      rw [Fintype.linearIndependent_iff] at hlj
      push Not at hlj
      obtain ⟨cs, hsum0, a₁, ha₁⟩ := hlj
      let supp := Finset.univ.filter fun a : Fin n ↦ cs a ≠ 0
      have hsupp_ne : supp.Nonempty :=
      ⟨a₁, Finset.mem_filter.mpr ⟨Finset.mem_univ a₁, ha₁⟩⟩
      obtain ⟨a₀, ha₀_mem, ha₀_max⟩ := Finset.exists_mem_eq_sup' hsupp_ne
        (fun a ↦ S.ordT j (b a : F))
      have ha₀_ne : cs a₀ ≠ 0 := (Finset.mem_filter.mp ha₀_mem).2
      have ha₀_ge : ∀ a : Fin n, cs a ≠ 0 →
        S.ordT j (b a : F) ≤ S.ordT j (b a₀ : F) := fun a ha ↦ by
        rw [← ha₀_max]; exact Finset.le_sup' (fun a' ↦ S.ordT j (b a' : F))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
      let coeffA : Fin n → LaurentSeries K := fun a ↦
        if cs a = 0 then 0 else
          HahnSeries.single (S.ordT j (b a₀ : F) - S.ordT j (b a : F)) (cs a / cs a₀)
      have hcoeffA_a0 : coeffA a₀ = 1 := by simp [coeffA, ha₀_ne]
      let v' : V := ∑ a : Fin n, coeffA a • b a
      let b'Fun : Fin n → V := Function.update b a₀ v'
      have hb'Fun_li : LinearIndependent (LaurentSeries K) b'Fun := by
        rw [Fintype.linearIndependent_iff]
        intro d hd
        have hexp : ∑ a : Fin n,
            ((if a = a₀ then 0 else d a) + d a₀ * coeffA a) • b a = 0 := by
          rw [← hd]
          have hupd : ∑ a : Fin n, d a • b'Fun a =
              d a₀ • v' + ∑ a ∈ Finset.univ.erase a₀, d a • b a := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
            congr 1
            · simp [b'Fun]
            · refine Finset.sum_congr rfl fun a ha ↦ by
                simp [b'Fun, Finset.ne_of_mem_erase ha]
          rw [hupd]
          simp only [v', Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
          rw [add_comm]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
          simp only [↓reduceIte, zero_smul, zero_add]
          refine Finset.sum_congr rfl fun a ha ↦ by simp [Finset.ne_of_mem_erase ha]
        have hcoef0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hexp
        have hd_a0 : d a₀ = 0 := by
          simpa [hcoeffA_a0] using hcoef0 a₀
        intro a
        by_cases ha : a = a₀
        · subst ha; exact hd_a0
        · simpa [ha, hd_a0] using hcoef0 a
      have hb'Fun_sp : Submodule.span (LaurentSeries K) (Set.range b'Fun) = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          (by rw [finrank_span_eq_card hb'Fun_li, Fintype.card_fin])
      let b' : Module.Basis (Fin n) (LaurentSeries K) V := Module.Basis.mk hb'Fun_li hb'Fun_sp.ge
      have hb'_val : ∀ a : Fin n, b' a = b'Fun a := fun a ↦ by simp [b']
      have hv'_ne : (v' : F) ≠ 0 := fun h0 ↦
        b'.ne_zero a₀ (Subtype.ext (by rw [hb'_val]; simpa [b'Fun] using h0))
      have hv'_coeff0 : (S.eval i (v' : F)).coeff 0 =
          ∑ a : Fin n, (coeffA a).coeff 0 • S.lead i (b a : F) := by
        have hv'F : (v' : F) = ∑ a : Fin n, coeffA a • (b a : F) := by
          simp [v']
        rw [hv'F, map_sum, HahnSeries.coeff_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases hcsa : cs a = 0
        · simp [coeffA, hcsa]
        · simp only [coeffA, hcsa, ↓reduceIte, Algebra.smul_def, map_mul, S.eval_scalar]
          have hsing : laurentMap (algebraMap K E)
              (HahnSeries.single (S.ordT j (b a₀ : F) - S.ordT j (b a : F)) (cs a / cs a₀)) =
              HahnSeries.single (S.ordT j (b a₀ : F) - S.ordT j (b a : F))
                (algebraMap K E (cs a / cs a₀)) := by
            ext s; change algebraMap K E ((HahnSeries.single _ _).coeff s) = _
            rw [HahnSeries.coeff_single, HahnSeries.coeff_single]; split_ifs <;> simp
          rw [hsing, HahnSeries.coeff_single_mul, HahnSeries.coeff_single]
          by_cases heq : S.ordT j (b a₀ : F) - S.ordT j (b a : F) = 0
          · simp only [heq, ↓reduceIte, sub_zero]
            have horda : (S.eval i (b a : F)).order = 0 := hord a
            have hlc : (S.eval i (b a : F)).coeff 0 = S.lead i (b a : F) := by
              rw [← horda]; exact HahnSeries.leadingCoeff_eq.symm
            rw [hlc]
          · have hpos : 0 < S.ordT j (b a₀ : F) - S.ordT j (b a : F) :=
              lt_of_le_of_ne (by linarith [ha₀_ge a hcsa]) (Ne.symm heq)
            have horda : (S.eval i (b a : F)).order = 0 := hord a
            simp only [Ne.symm heq, ↓reduceIte, map_zero, zero_mul]
            rw [HahnSeries.coeff_eq_zero_of_lt_order (by rw [horda]; omega), mul_zero]
      have hv'_c0_ne : (S.eval i (v' : F)).coeff 0 ≠ 0 := by
        rw [hv'_coeff0]
        intro h0
        have := Fintype.linearIndependent_iff.mp hlead (fun a ↦ (coeffA a).coeff 0) h0 a₀
        rw [hcoeffA_a0] at this; simp at this
      have hv'_ord_i : S.ordT i (v' : F) = 0 := by
        refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hv'_c0_ne) ?_
        by_contra hlt; push Not at hlt
        have hc0 : (S.eval i (v' : F)).coeff (S.ordT i (v' : F)) = 0 := by
          have hv'F : (v' : F) = ∑ a : Fin n, coeffA a • (b a : F) := by
            simp [v']
          rw [hv'F, map_sum, HahnSeries.coeff_sum]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          rw [Algebra.smul_def, map_mul, S.eval_scalar]
          by_cases hca : coeffA a = 0
          · simp [hca]
          · have hcsa : cs a ≠ 0 := fun h0 ↦ hca (by simp [coeffA, h0])
            have hbne : (b a : F) ≠ 0 := fun h0 ↦ b.ne_zero a (Subtype.ext h0)
            have h1 := S.ordT_smul i hca hbne
            simp only [ordT_def, Algebra.smul_def, map_mul, S.eval_scalar] at h1
            have hord_nn : 0 ≤
                (laurentMap (algebraMap K E) (coeffA a) * S.eval i (b a : F)).order := by
              have horda : (S.eval i (b a : F)).order = 0 := hord a
              rw [h1, horda, add_zero]
              simp only [coeffA, hcsa, ↓reduceIte,
                HahnSeries.order_single (div_ne_zero hcsa ha₀_ne)]
              linarith [ha₀_ge a hcsa]
            have hlt' : S.ordT i (v' : F) <
                (laurentMap (algebraMap K E) (coeffA a) * S.eval i (b a : F)).order :=
              lt_of_lt_of_le hlt hord_nn
            rw [← hv'F]; exact HahnSeries.coeff_eq_zero_of_lt_order hlt'
        exact HahnSeries.coeff_order_eq_zero.not.mpr (S.eval_ne_zero i hv'_ne) hc0
      have hv'_lead_i : S.lead i (v' : F) =
          ∑ a : Fin n, (coeffA a).coeff 0 • S.lead i (b a : F) := by
        rw [← hv'_coeff0, ← hv'_ord_i]
        exact HahnSeries.leadingCoeff_eq
      have hb'_ord : ∀ a : Fin n, S.ordT i (b' a : F) = 0 := fun a ↦ by
        rw [hb'_val]; dsimp only [b'Fun]
        by_cases ha : a = a₀
        · subst ha; simpa using hv'_ord_i
        · simp [ha, hord a]
      have hb'_lead : LinearIndependent K (fun a : Fin n ↦ S.lead i (b' a : F)) := by
        rw [Fintype.linearIndependent_iff]
        intro μ hμ
        have hexp : ∑ a : Fin n,
            ((if a = a₀ then 0 else μ a) + μ a₀ * (coeffA a).coeff 0) •
              S.lead i (b a : F) = 0 := by
          rw [← hμ]
          have hupd : ∑ a : Fin n, μ a • S.lead i (b' a : F) =
              μ a₀ • S.lead i (v' : F) +
              ∑ a ∈ Finset.univ.erase a₀, μ a • S.lead i (b a : F) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
            congr 1
            · rw [hb'_val]; simp [b'Fun]
            · refine Finset.sum_congr rfl fun a ha ↦ by
                rw [hb'_val]; simp [b'Fun, Finset.ne_of_mem_erase ha]
          rw [hupd, hv'_lead_i]
          simp only [Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
          rw [add_comm]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
          simp only [↓reduceIte, zero_smul, zero_add]
          refine Finset.sum_congr rfl fun a ha ↦ by simp [Finset.ne_of_mem_erase ha]
        have hcoef0 := Fintype.linearIndependent_iff.mp hlead _ hexp
        have hμ_a0 : μ a₀ = 0 := by
          simpa [hcoeffA_a0] using hcoef0 a₀
        intro a
        by_cases ha : a = a₀
        · subst ha; exact hμ_a0
        · simpa [ha, hμ_a0] using hcoef0 a
      have hv'_ord_j : S.ordT j (b a₀ : F) < S.ordT j (v' : F) := by
        have hcoeff_le : ∀ t : ℤ, t ≤ S.ordT j (b a₀ : F) →
          (S.eval j (v' : F)).coeff t = 0 := by
          intro t ht
          have hv'F : (v' : F) = ∑ a : Fin n, coeffA a • (b a : F) := by
            simp [v']
          rw [hv'F, map_sum, HahnSeries.coeff_sum]
          have hterm : ∀ a : Fin n,
              (S.eval j (coeffA a • (b a : F))).coeff t =
              if cs a = 0 then 0 else
                algebraMap K E (cs a / cs a₀) *
                  (S.eval j (b a : F)).coeff
                    (t - (S.ordT j (b a₀ : F) - S.ordT j (b a : F))) := by
            intro a
            by_cases hcsa : cs a = 0
            · simp [coeffA, hcsa]
            · simp only [coeffA, hcsa, ↓reduceIte, Algebra.smul_def, map_mul, S.eval_scalar]
              have hsing : laurentMap (algebraMap K E)
                  (HahnSeries.single (S.ordT j (b a₀ : F) - S.ordT j (b a : F))
                    (cs a / cs a₀)) =
                  HahnSeries.single (S.ordT j (b a₀ : F) - S.ordT j (b a : F))
                    (algebraMap K E (cs a / cs a₀)) := by
                ext s; change algebraMap K E ((HahnSeries.single _ _).coeff s) = _
                rw [HahnSeries.coeff_single, HahnSeries.coeff_single]; split_ifs <;> simp
              rw [hsing, HahnSeries.coeff_single_mul]
          rw [Finset.sum_congr rfl fun a _ ↦ hterm a]
          rcases lt_or_eq_of_le ht with hlt | rfl
          · refine Finset.sum_eq_zero fun a _ ↦ ?_
            split_ifs
            · rfl
            · have hlt' : t - (S.ordT j (b a₀ : F) - S.ordT j (b a : F)) <
                  (S.eval j (b a : F)).order := by
                simp only [ordT_def] at hlt ⊢; omega
              rw [HahnSeries.coeff_eq_zero_of_lt_order hlt', mul_zero]
          · have hsum_lead : ∑ a : Fin n,
                (if cs a = 0 then 0 else algebraMap K E (cs a / cs a₀) *
                  (S.eval j (b a : F)).coeff
                    (S.ordT j (b a₀ : F) - (S.ordT j (b a₀ : F) - S.ordT j (b a : F)))) =
                algebraMap K E (cs a₀)⁻¹ * ∑ a : Fin n, cs a • S.lead j (b a : F) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              by_cases hcsa : cs a = 0
              · simp [hcsa]
              · simp only [hcsa, ↓reduceIte, sub_sub_cancel]
                have hlc : (S.eval j (b a : F)).coeff (S.ordT j (b a : F)) = S.lead j (b a : F) :=
                HahnSeries.leadingCoeff_eq.symm
                rw [hlc, div_eq_mul_inv, map_mul, Algebra.smul_def]; ring
            rw [hsum_lead, hsum0, mul_zero]
        by_contra hnotlt; push Not at hnotlt
        exact HahnSeries.coeff_order_eq_zero.not.mpr (S.eval_ne_zero j hv'_ne) (hcoeff_le _ hnotlt)
      have hsum_inc : ∑ a : Fin n, S.ordT j (b a : F) < ∑ a : Fin n, S.ordT j (b' a : F) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
        have hrest : ∑ a ∈ Finset.univ.erase a₀, S.ordT j (b' a : F) =
            ∑ a ∈ Finset.univ.erase a₀, S.ordT j (b a : F) :=
          Finset.sum_congr rfl fun a ha ↦ by rw [hb'_val]; simp [b'Fun, Finset.ne_of_mem_erase ha]
        rw [hrest, hb'_val]; simp only [b'Fun, Function.update_self]; linarith
      have hslack' : ((n : ℤ) * B - ∑ a : Fin n, S.ordT j (b' a : F)).toNat ≤ k := by
        have := hsum_le b' hb'_ord; omega
      exact ih b' hb'_ord hb'_lead hslack'

/-- Over an algebraically closed field `K`, any two nonzero functions `x, y ∈ E` with the same
order at a place `P : Place K E` admit a scalar `c : K` such that `x - c • y = 0` or
`P.ord x < P.ord (x - c • y)`. -/
private theorem exists_sub_smul_ord_gt (hE : IsFunctionField K E) (P : Place K E)
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) (hord : P.ord x = P.ord y) :
    ∃ c : K, x - c • y = 0 ∨ P.ord x < P.ord (x - c • y) := by
  have h1 : P.degree = 1 := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hE
  have hmem : x / y ∈ P.integers := by
    rw [P.mem_integers_iff_ord_nonneg, P.ord_div hx hy, hord, sub_self]
  obtain ⟨c, hc⟩ := (P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp h1) (x / y) hmem
  refine ⟨c, ?_⟩
  by_cases h0 : x - c • y = 0
  · exact Or.inl h0
  · right
    have hdiff_ne : x / y - algebraMap K E c ≠ 0 := fun hd ↦ h0 (by
      have h2 : x / y = algebraMap K E c := sub_eq_zero.mp hd
      rw [Algebra.smul_def, ← h2, div_mul_cancel₀ _ hy, sub_self])
    have hpos : 0 < P.ord (x / y - algebraMap K E c) :=
      (P.valuation_lt_one_iff_ord_pos hdiff_ne).mp hc
    have heq : x - c • y = (x / y - algebraMap K E c) * y := by
      rw [Algebra.smul_def, sub_mul, div_mul_cancel₀ _ hy]
    rw [heq, P.ord_mul hdiff_ne hy, ← hord]; linarith

/-- Every nonzero `v ∈ L(D_E)` has `P.ord v ≤ deg D_E - D_E P`. -/
private theorem ord_le_deg_sub_coeff_E (hE : IsFunctionField K E) (P : Place K E)
    (D_E : Divisor K E) {v : E} (hv : v ≠ 0) (hvD : v ∈ riemannRochSpace D_E) :
    P.ord v ≤ Divisor.degree D_E - D_E P := by
  classical
  have hdeg1 : ∀ Q : Place K E, (Q.degree : ℤ) = 1 := fun Q ↦ by
    exact_mod_cast Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hE
  let Ediv := Divisor.principal hE (Units.mk0 v hv) + D_E
  have hEc : ∀ Q : Place K E, Ediv Q = Q.ord v + D_E Q := fun Q ↦ by
    change (Divisor.principal hE (Units.mk0 v hv)).coeff Q + D_E Q = _
    rw [Divisor.coeff_principal hE (Units.mk0 v hv) Q]; rfl
  have hnn : ∀ Q : Place K E, 0 ≤ Ediv Q := fun Q ↦ by
    have h1 := (mem_riemannRochSpace_iff_neg_le_ord hv).mp hvD Q
    change -(D_E Q) ≤ Q.ord v at h1
    rw [hEc Q]; linarith
  have hdeg : Divisor.degree Ediv = Divisor.degree D_E := by
    simp [Ediv, Divisor.degree_principal hE]
  let T := Ediv.support ∪ {P}
  have hsumT : ∑ Q ∈ T, Ediv Q = Divisor.degree D_E := by
    rw [← hdeg, Divisor.degree_eq_sum_support]
    have h1 : ∑ Q ∈ Ediv.support, Ediv Q = ∑ Q ∈ Ediv.support, Ediv Q * (Q.degree : ℤ) :=
      Finset.sum_congr rfl fun Q _ ↦ by rw [hdeg1 Q, mul_one]
    rw [← h1]; symm
    exact Finset.sum_subset Finset.subset_union_left fun Q _ hnot ↦
      Finsupp.notMem_support_iff.mp hnot
  have hP_le : Ediv P ≤ ∑ Q ∈ T, Ediv Q :=
    Finset.single_le_sum (fun Q _ ↦ hnn Q)
      (Finset.mem_union_right _ (Finset.mem_singleton_self P))
  rw [hsumT, hEc P] at hP_le; linarith

omit [IsAlgClosed K] in
/-- Elementary transvection preserves `K`-linear independence and span. -/
private theorem update_sub_smul_basis_E {n : ℕ} {w : Fin n → E} (hw_li : LinearIndependent K w)
    {a b : Fin n} (hne : a ≠ b) (c : K) :
    LinearIndependent K (Function.update w a (w a - c • w b)) ∧
    Submodule.span K (Set.range (Function.update w a (w a - c • w b))) =
      Submodule.span K (Set.range w) := by
  classical
  let v' : E := w a - c • w b
  let w' : Fin n → E := Function.update w a v'
  have hw'_li : LinearIndependent K w' := by
    rw [Fintype.linearIndependent_iff]
    intro μ hμ
    have hexp : ∑ t : Fin n, (μ t + (if t = b then -(μ a * c) else 0)) • w t = 0 := by
      rw [← hμ]
      have h1 : ∑ t : Fin n, μ t • w' t =
          μ a • (w a - c • w b) + ∑ t ∈ Finset.univ.erase a, μ t • w t := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        congr 1
        · simp [w', v']
        · refine Finset.sum_congr rfl fun t ht ↦ by simp [w', Finset.ne_of_mem_erase ht]
      have h2 : ∑ t : Fin n, μ t • w t =
          μ a • w a + ∑ t ∈ Finset.univ.erase a, μ t • w t :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
      simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_smul, h1, h2, smul_sub, smul_smul]
      abel
    have h0 := Fintype.linearIndependent_iff.mp hw_li _ hexp
    have hμa : μ a = 0 := by
      have h1 := h0 a; simp only [hne, ↓reduceIte, add_zero] at h1; exact h1
    intro t
    have h1 := h0 t; simp only [hμa, zero_mul, neg_zero, ite_self, add_zero] at h1; exact h1
  have hw'_sp : Submodule.span K (Set.range w') = Submodule.span K (Set.range w) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩
      by_cases hta : t = a
      · subst t; simp only [w', Function.update_self, v']
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨a, rfl⟩)
          (Submodule.smul_mem _ c (Submodule.subset_span ⟨b, rfl⟩))
      · simp only [w', Function.update_of_ne hta]; exact Submodule.subset_span ⟨t, rfl⟩
    · rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩
      by_cases hta : t = a
      · subst t
        have hwa_eq : w a = w' a + c • w' b := by
          simp [w', v', Function.update_of_ne hne.symm]
        rw [hwa_eq]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨a, rfl⟩)
          (Submodule.smul_mem _ c (Submodule.subset_span ⟨b, rfl⟩))
      · have : w t = w' t := by simp [w', hta]
        rw [this]; exact Submodule.subset_span ⟨t, rfl⟩
  exact ⟨hw'_li, hw'_sp⟩

/-- **Triangular elimination at a place `P : Place K E`** for any finite-dimensional `K`-subspace
`U ⊆ L(D_E)` (given a `K`-basis `u` with `∀ a, u a ∈ L(D_E)`): produces a `K`-basis
`u' : Fin n → E` spanning the SAME `K`-subspace with strictly distinct `P`-orders! -/
theorem exists_place_adapted_basis_E (hE : IsFunctionField K E) (P : Place K E)
    (D_E : Divisor K E) {n : ℕ} (u : Fin n → E) (hu_li : LinearIndependent K u)
    (hu_mem : ∀ a : Fin n, u a ∈ riemannRochSpace D_E) :
    ∃ u' : Fin n → E,
      LinearIndependent K u' ∧
      Submodule.span K (Set.range u') = Submodule.span K (Set.range u) ∧
      Function.Injective (fun a : Fin n ↦ P.ord (u' a)) := by
  classical
  let B : ℤ := Divisor.degree D_E - D_E P
  let S0 : Submodule K E := Submodule.span K (Set.range u)
  have hS0_le : S0 ≤ riemannRochSpace D_E :=
    Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hu_mem a)
  suffices hrec : ∀ (k : ℕ) (w : Fin n → E),
      LinearIndependent K w → Submodule.span K (Set.range w) = S0 →
      ((n : ℤ) * B - ∑ a : Fin n, P.ord (w a)).toNat ≤ k →
      ∃ u' : Fin n → E, LinearIndependent K u' ∧ Submodule.span K (Set.range u') = S0 ∧
        Function.Injective (fun a : Fin n ↦ P.ord (u' a)) by
    exact hrec _ u hu_li rfl le_rfl
  intro k
  induction k with
  | zero =>
    intro w hw_li hw_sp hslack
    refine ⟨w, hw_li, hw_sp, ?_⟩
    intro a b hab
    by_contra hne
    obtain ⟨c, hc⟩ := exists_sub_smul_ord_gt hE P (hw_li.ne_zero a) (hw_li.ne_zero b) hab
    obtain ⟨hw'_li, hw'_sp⟩ := update_sub_smul_basis_E hw_li hne c
    have hv'_ne : w a - c • w b ≠ 0 := by have := hw'_li.ne_zero a; simpa using this
    have hv'_ord : P.ord (w a) < P.ord (w a - c • w b) := hc.resolve_left hv'_ne
    have hv'_in : w a - c • w b ∈ riemannRochSpace D_E :=
      hS0_le (hw_sp ▸ hw'_sp ▸ Submodule.subset_span ⟨a, by simp⟩)
    have hv'_leB : P.ord (w a - c • w b) ≤ B := ord_le_deg_sub_coeff_E hE P D_E hv'_ne hv'_in
    have hwa_leB : ∀ t : Fin n, P.ord (w t) ≤ B := fun t ↦
      ord_le_deg_sub_coeff_E hE P D_E (hw_li.ne_zero t)
        (hS0_le (hw_sp ▸ Submodule.subset_span ⟨t, rfl⟩))
    have hwa_eqB : P.ord (w a) = B := by
      by_contra hneB
      have hstrict : ∑ t : Fin n, P.ord (w t) < ∑ _t : Fin n, B :=
        Finset.sum_lt_sum (fun t _ ↦ hwa_leB t)
          ⟨a, Finset.mem_univ a, lt_of_le_of_ne (hwa_leB a) hneB⟩
      simp at hstrict; omega
    omega
  | succ k ih =>
    intro w hw_li hw_sp hslack
    by_cases hinj : Function.Injective (fun a : Fin n ↦ P.ord (w a))
    · exact ⟨w, hw_li, hw_sp, hinj⟩
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨a, b, hab, hne⟩ := hinj
      obtain ⟨c, hc⟩ := exists_sub_smul_ord_gt hE P (hw_li.ne_zero a) (hw_li.ne_zero b) hab
      obtain ⟨hw'_li, hw'_sp⟩ := update_sub_smul_basis_E hw_li hne c
      let w' := Function.update w a (w a - c • w b)
      have hv'_ne : w a - c • w b ≠ 0 := by have := hw'_li.ne_zero a; simpa using this
      have hv'_ord : P.ord (w a) < P.ord (w a - c • w b) := hc.resolve_left hv'_ne
      have hsum_inc : ∑ t : Fin n, P.ord (w t) < ∑ t : Fin n, P.ord (w' t) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hrest : ∑ t ∈ Finset.univ.erase a, P.ord (w' t) =
            ∑ t ∈ Finset.univ.erase a, P.ord (w t) :=
          Finset.sum_congr rfl fun t ht ↦ by simp [w', Finset.ne_of_mem_erase ht]
        rw [hrest]; simp only [w', Function.update_self]; linarith
      have hsum'_le : ∑ t : Fin n, P.ord (w' t) ≤ (n : ℤ) * B := by
        calc ∑ t : Fin n, P.ord (w' t) ≤ ∑ _t : Fin n, B := Finset.sum_le_sum fun t _ ↦
              ord_le_deg_sub_coeff_E hE P D_E (hw'_li.ne_zero t)
                (hS0_le (hw_sp ▸ hw'_sp ▸ Submodule.subset_span ⟨t, rfl⟩))
          _ = (n : ℤ) * B := by simp
      exact ih w' hw'_li (hw'_sp.trans hw_sp) (by omega)

/-- **Simultaneous `(p, q)`-adapted (Bruhat) basis on `E`**: for any finite-dimensional `K`-subspace
`U ⊆ L(D_E)` (given a `K`-basis `u`), there exists a `K`-basis `u' : Fin n → E` spanning
the SAME `K`-subspace whose `p`-orders are strictly distinct AND whose `q`-orders are strictly
distinct! -/
theorem exists_simultaneous_pq_basis_E (hE : IsFunctionField K E) (p q : Place K E)
    (D_E : Divisor K E) {n : ℕ} (u : Fin n → E) (hu_li : LinearIndependent K u)
    (hu_mem : ∀ a : Fin n, u a ∈ riemannRochSpace D_E) :
    ∃ u' : Fin n → E,
      LinearIndependent K u' ∧
      Submodule.span K (Set.range u') = Submodule.span K (Set.range u) ∧
      Function.Injective (fun a : Fin n ↦ p.ord (u' a)) ∧
      Function.Injective (fun a : Fin n ↦ q.ord (u' a)) := by
  classical
  obtain ⟨u₀, hu₀_li, hu₀_sp, hu₀_pinj⟩ :=
    exists_place_adapted_basis_E hE p D_E u hu_li hu_mem
  let B : ℤ := Divisor.degree D_E - D_E q
  let S0 : Submodule K E := Submodule.span K (Set.range u)
  have hS0_le : S0 ≤ riemannRochSpace D_E :=
    Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hu_mem a)
  suffices hrec : ∀ (k : ℕ) (w : Fin n → E),
      LinearIndependent K w → Submodule.span K (Set.range w) = S0 →
      Function.Injective (fun a : Fin n ↦ p.ord (w a)) →
      ((n : ℤ) * B - ∑ a : Fin n, q.ord (w a)).toNat ≤ k →
      ∃ u' : Fin n → E, LinearIndependent K u' ∧ Submodule.span K (Set.range u') = S0 ∧
        Function.Injective (fun a : Fin n ↦ p.ord (u' a)) ∧
        Function.Injective (fun a : Fin n ↦ q.ord (u' a)) by
    exact hrec _ u₀ hu₀_li hu₀_sp hu₀_pinj le_rfl
  intro k
  induction k with
  | zero =>
    intro w hw_li hw_sp hw_pinj hslack
    refine ⟨w, hw_li, hw_sp, hw_pinj, ?_⟩
    intro a₁ b₁ hab₁
    by_contra hne₁
    have hex_pair : ∃ a b : Fin n, a ≠ b ∧ q.ord (w a) = q.ord (w b) ∧
        p.ord (w a) < p.ord (w b) := by
      rcases lt_or_gt_of_ne (fun h ↦ hne₁ (hw_pinj h)) with hlt | hgt
      · exact ⟨a₁, b₁, hne₁, hab₁, hlt⟩
      · exact ⟨b₁, a₁, Ne.symm hne₁, hab₁.symm, hgt⟩
    obtain ⟨a, b, hne, hab, _⟩ := hex_pair
    obtain ⟨c, hc⟩ := exists_sub_smul_ord_gt hE q (hw_li.ne_zero a) (hw_li.ne_zero b) hab
    obtain ⟨hw'_li, hw'_sp⟩ := update_sub_smul_basis_E hw_li hne c
    have hv'_ne : w a - c • w b ≠ 0 := by have := hw'_li.ne_zero a; simpa using this
    have hv'_qord : q.ord (w a) < q.ord (w a - c • w b) := hc.resolve_left hv'_ne
    have hv'_leB : q.ord (w a - c • w b) ≤ B :=
      ord_le_deg_sub_coeff_E hE q D_E hv'_ne
        (hS0_le (hw_sp ▸ hw'_sp ▸ Submodule.subset_span ⟨a, by simp⟩))
    have hwa_leB : ∀ t : Fin n, q.ord (w t) ≤ B := fun t ↦
      ord_le_deg_sub_coeff_E hE q D_E (hw_li.ne_zero t)
        (hS0_le (hw_sp ▸ Submodule.subset_span ⟨t, rfl⟩))
    have hwa_eqB : q.ord (w a) = B := by
      by_contra hneB
      have hstrict : ∑ t : Fin n, q.ord (w t) < ∑ _t : Fin n, B :=
        Finset.sum_lt_sum (fun t _ ↦ hwa_leB t)
          ⟨a, Finset.mem_univ a, lt_of_le_of_ne (hwa_leB a) hneB⟩
      simp at hstrict; omega
    omega
  | succ k ih =>
    intro w hw_li hw_sp hw_pinj hslack
    by_cases hqinj : Function.Injective (fun a : Fin n ↦ q.ord (w a))
    · exact ⟨w, hw_li, hw_sp, hw_pinj, hqinj⟩
    · simp only [Function.Injective, not_forall] at hqinj
      obtain ⟨a₁, b₁, hab₁, hne₁⟩ := hqinj
      have hex_pair : ∃ a b : Fin n, a ≠ b ∧ q.ord (w a) = q.ord (w b) ∧
          p.ord (w a) < p.ord (w b) := by
        rcases lt_or_gt_of_ne (fun h ↦ hne₁ (hw_pinj h)) with hlt | hgt
        · exact ⟨a₁, b₁, hne₁, hab₁, hlt⟩
        · exact ⟨b₁, a₁, Ne.symm hne₁, hab₁.symm, hgt⟩
      obtain ⟨a, b, hne, hab, hp_lt⟩ := hex_pair
      obtain ⟨c, hc⟩ := exists_sub_smul_ord_gt hE q (hw_li.ne_zero a) (hw_li.ne_zero b) hab
      obtain ⟨hw'_li, hw'_sp⟩ := update_sub_smul_basis_E hw_li hne c
      let v' : E := w a - c • w b
      let w' : Fin n → E := Function.update w a v'
      have hv'_ne : v' ≠ 0 := by have := hw'_li.ne_zero a; simpa using this
      have hv'_pord : p.ord v' = p.ord (w a) := by
        by_cases hc0 : c = 0
        · simp [v', hc0]
        · have hcalg : algebraMap K E c ≠ 0 := fun h0 ↦
            hc0 ((algebraMap K E).injective (h0.trans (map_zero _).symm))
          have hneg_ne : -(c • w b) ≠ 0 := by
            rw [neg_ne_zero, Algebra.smul_def]; exact mul_ne_zero hcalg (hw_li.ne_zero b)
          have hlt_p : p.ord (w a) < p.ord (-(c • w b)) := by
            rw [Place.ord_neg, Algebra.smul_def, p.ord_mul hcalg (hw_li.ne_zero b),
              p.ord_algebraMap c, zero_add]
            exact hp_lt
          have h1 := p.ord_add_eq_min_of_ord_ne (hw_li.ne_zero a) hneg_ne (ne_of_lt hlt_p)
          rw [min_eq_left hlt_p.le] at h1
          simpa [v', sub_eq_add_neg] using h1
      have hw'_pinj : Function.Injective (fun t : Fin n ↦ p.ord (w' t)) := by
        have hpeq : (fun t : Fin n ↦ p.ord (w' t)) = (fun t : Fin n ↦ p.ord (w t)) :=
          funext fun t ↦ by
            by_cases hta : t = a
            · subst t; simp [w', hv'_pord]
            · simp [w', hta]
        rw [hpeq]; exact hw_pinj
      have hv'_qord : q.ord (w a) < q.ord v' := hc.resolve_left hv'_ne
      have hsum_inc : ∑ t : Fin n, q.ord (w t) < ∑ t : Fin n, q.ord (w' t) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hrest : ∑ t ∈ Finset.univ.erase a, q.ord (w' t) =
            ∑ t ∈ Finset.univ.erase a, q.ord (w t) :=
          Finset.sum_congr rfl fun t ht ↦ by simp [w', Finset.ne_of_mem_erase ht]
        rw [hrest]; simp only [w', Function.update_self]; linarith
      have hsum'_le : ∑ t : Fin n, q.ord (w' t) ≤ (n : ℤ) * B := by
        calc ∑ t : Fin n, q.ord (w' t) ≤ ∑ _t : Fin n, B := Finset.sum_le_sum fun t _ ↦
              ord_le_deg_sub_coeff_E hE q D_E (hw'_li.ne_zero t)
                (hS0_le (hw_sp ▸ hw'_sp ▸ Submodule.subset_span ⟨t, rfl⟩))
          _ = (n : ℤ) * B := by simp
      exact ih w' hw'_li (hw'_sp.trans hw_sp) hw'_pinj (by omega)

end AdaptedBases

end EllipticChainSpec

end AlgebraicGeometry
