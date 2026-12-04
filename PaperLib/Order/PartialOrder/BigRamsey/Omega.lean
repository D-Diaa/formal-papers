module

public import PaperLib.Order.PartialOrder.BigRamsey.Defs
public import Mathlib.SetTheory.Ordinal.Arithmetic

import PaperLib.SetTheory.Cardinal.PartitionCalculus
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Big Ramsey Degrees of $\omega$ and $\omega \cdot k$

This module establishes the foundational big Ramsey degree evaluations for the countable infinite
well-order $\omega$ (represented by `ℕ`, `Set.Iio (ω : Ordinal.{u})`, and
`(ω : Ordinal.{u}).ToType`) and its finite lexicographic multiples $\omega \cdot k$ (represented
by `Fin k ×ₗ ℕ`, `Set.Iio (ω * (k : Ordinal.{u}))`, and `(ω * (k : Ordinal.{u})).ToType`):

1. **Infinite Ramsey's Theorem (`PaperLib.Nat.hasBigRamseyBound_one`,
   `PaperLib.Nat.bigRamseyDegree_eq_one`)**: for every `n : ℕ`,
   `PaperLib.Order.bigRamseyDegree n ℕ = 1`.
2. **Lexicographic Finite Multiples (`PaperLib.Order.hasBigRamseyBound_lexProd_fin_nat`,
   `PaperLib.Order.bigRamseyDegree_lexProd_fin_nat`)**: for all `n, k : ℕ`,
   `PaperLib.Order.bigRamseyDegree n (Fin k ×ₗ ℕ) = ((k ^ n : ℕ) : ℕ∞)`.
3. **Countable Ordinals (`PaperLib.Ordinal.iioOmega0OrderIso`,
   `PaperLib.Ordinal.iioOmega0MulNatCastOrderIso`)**: explicit order isomorphisms transporting these
   evaluations to `Set.Iio (ω : Ordinal.{u})`, `(ω : Ordinal.{u}).ToType`,
   `Set.Iio (ω * (k : Ordinal.{u}))`, and `(ω * (k : Ordinal.{u})).ToType`.

## Main declarations

- `PaperLib.Nat.hasBigRamseyBound_one`, `PaperLib.Nat.bigRamseyDegree_eq_one`
- `PaperLib.Order.hasBigRamseyBound_lexProd_fin_nat`,
  `PaperLib.Order.bigRamseyDegree_lexProd_fin_nat`
- `PaperLib.Ordinal.iioOmega0OrderIso`, `PaperLib.Ordinal.iioOmega0OrderIso_apply`,
  `PaperLib.Ordinal.iioOmega0OrderIso_symm_apply`
- `PaperLib.Ordinal.iioOmega0MulNatCastOrderIso`,
  `PaperLib.Ordinal.iioOmega0MulNatCastOrderIso_apply`,
  `PaperLib.Ordinal.iioOmega0MulNatCastOrderIso_symm_apply`
- `PaperLib.Ordinal.bigRamseyDegree_Iio_omega0`, `PaperLib.Ordinal.bigRamseyDegree_toType_omega0`,
  `PaperLib.Ordinal.bigRamseyDegree_Iio_omega0_mul_natCast`,
  `PaperLib.Ordinal.bigRamseyDegree_toType_omega0_mul_natCast`
-/

open scoped Ordinal

public section

namespace PaperLib

namespace Nat

/-- Every finite coloring of `n`-element subsets of `ℕ` admits an order-isomorphic monochromatic
subset: `PaperLib.Order.HasBigRamseyBound ℕ n 1`. -/
theorem hasBigRamseyBound_one (n : ℕ) : Order.HasBigRamseyBound ℕ n 1 := by
  refine Order.hasBigRamseyBound_of_orderEmbedding fun r c ↦ ?_
  obtain ⟨g, hg, hmono⟩ := Set.exists_strictMono_isMonochromatic_range c
  obtain ⟨a, ha⟩ := Set.isMonochromatic_iff.mp hmono
  exact ⟨OrderEmbedding.ofStrictMono g hg,
    Order.isTHomogeneous_one_of_forall_eq a fun e he ↦ ha e he⟩

/-- The big Ramsey degree of `n`-element subsets of `ℕ` is `1`. -/
@[simp]
theorem bigRamseyDegree_eq_one (n : ℕ) : Order.bigRamseyDegree n ℕ = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using Order.bigRamseyDegree_le_natCast_iff.mpr (hasBigRamseyBound_one n)
  · have hne : Nonempty (Set.powersetCard ℕ n) :=
      ⟨⟨Finset.range n, Set.powersetCard.mem_iff.mpr (Finset.card_range n)⟩⟩
    simpa using Order.natCast_add_one_le_bigRamseyDegree_iff.mpr
      (Order.not_hasBigRamseyBound_zero_of_nonempty ℕ n)

end Nat

namespace Order

section LexProdFinNat

private theorem code_injective {k : ℕ} :
    Function.Injective (fun z : Fin k ×ₗ ℕ ↦ k * (ofLex z).2 + (ofLex z).1.1) := by
  intro z₁ z₂ hz
  have h1 : (ofLex z₁).1.1 < k := (ofLex z₁).1.2
  have h2 : (ofLex z₂).1.1 < k := (ofLex z₂).1.2
  have hlt_mul : ∀ {a b q₁ q₂ : ℕ}, a < k → q₁ < q₂ → k * q₁ + a < k * q₂ + b := by
    intro a b q₁ q₂ ha hq
    refine lt_of_lt_of_le (Nat.add_lt_add_left ha _) ?_
    rw [← Nat.mul_succ]
    exact le_trans (Nat.mul_le_mul_left k hq) (Nat.le_add_right _ _)
  have hq : (ofLex z₁).2 = (ofLex z₂).2 := by
    rcases lt_trichotomy (ofLex z₁).2 (ofLex z₂).2 with hlt | heq | hlt
    · exact absurd hz (hlt_mul h1 hlt).ne
    · exact heq
    · exact absurd hz.symm (hlt_mul h2 hlt).ne
  have hr : (ofLex z₁).1 = (ofLex z₂).1 := Fin.ext (by dsimp only at hz; rw [hq] at hz; omega)
  exact ofLex.injective (Prod.ext hr hq)

private theorem hasBigRamseyBound_lexProd_fin_nat_pos (n : ℕ) {k : ℕ} (hk : 0 < k) :
    HasBigRamseyBound (Fin k ×ₗ ℕ) n (k ^ n) := by
  refine hasBigRamseyBound_of_orderEmbedding fun r c ↦ ?_
  let cTuple : (Fin n → ℕ) → (Fin n → Fin k) → Fin (r + 1) := fun v ↦
    if hv : StrictMono v then
      fun g ↦ c ⟨Finset.univ.map ⟨fun j ↦ toLex (g j, v j), fun i j hij ↦ by
        have hv_eq : v i = v j := congrArg (fun x : Fin k ×ₗ ℕ ↦ (ofLex x).2) hij
        exact hv.injective hv_eq⟩, by simp⟩
    else fun _ ↦ 0
  obtain ⟨p, G, hG, hmono⟩ := Set.exists_strictMono_tuple_color cTuple
  let φFun : Fin k ×ₗ ℕ → Fin k ×ₗ ℕ :=
    fun x ↦ toLex ((ofLex x).1, G (k * (ofLex x).2 + (ofLex x).1.1))
  have hφ : StrictMono φFun := by
    intro x y hxy
    rcases Prod.Lex.lt_iff.mp hxy with h1 | ⟨h1, h2⟩
    · exact Prod.Lex.lt_iff.mpr (Or.inl h1)
    · refine Prod.Lex.lt_iff.mpr (Or.inr ⟨h1, hG ?_⟩)
      have h1' : (ofLex x).1.1 = (ofLex y).1.1 := congrArg Fin.val h1
      rw [h1']
      exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h2 hk) _
  let φ : Fin k ×ₗ ℕ ↪o Fin k ×ₗ ℕ := OrderEmbedding.ofStrictMono φFun hφ
  refine ⟨φ, Finset.univ.image p, ?_, fun e he ↦ ?_⟩
  · refine Finset.card_image_le.trans ?_
    simp
  · classical
    choose z hz_eq using fun x : (e : Finset (Fin k ×ₗ ℕ)) ↦ Set.mem_range.mp (he x.2)
    have hz_inj : Function.Injective z := fun x y hxy ↦
      Subtype.ext ((hz_eq x).symm.trans ((congrArg φ hxy).trans (hz_eq y)))
    let code : Fin k ×ₗ ℕ → ℕ := fun w ↦ k * (ofLex w).2 + (ofLex w).1.1
    let e₀ : Finset (Fin k ×ₗ ℕ) := (e : Finset (Fin k ×ₗ ℕ)).attach.map ⟨z, hz_inj⟩
    let s : Finset ℕ := e₀.map ⟨code, code_injective⟩
    have hs : s.card = n := by
      rw [Finset.card_map, Finset.card_map, Finset.card_attach]
      exact e.prop
    let u : Fin n ↪o ℕ := s.orderEmbOfFin hs
    choose w _ hw_code using fun j : Fin n ↦
      Finset.mem_map.mp (Finset.orderEmbOfFin_mem s hs j)
    let g : Fin n → Fin k := fun j ↦ (ofLex (w j)).1
    have hge : c e = p g := by
      have hu_strict : StrictMono (G ∘ u) := hG.comp u.strictMono
      have he_eq : e = ⟨Finset.univ.map ⟨fun j ↦ toLex (g j, (G ∘ u) j), fun i j hij ↦ by
          have hv_eq : (G ∘ u) i = (G ∘ u) j := by
            simpa using congrArg (fun x : Fin k ×ₗ ℕ ↦ (ofLex x).2) hij
          exact hu_strict.injective hv_eq⟩, by simp⟩ := by
        apply Subtype.ext
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          have hx₀ : z ⟨x, hx⟩ ∈ e₀ := by
            simp only [e₀, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
              Function.Embedding.coeFn_mk]
            exact ⟨x, hx, rfl⟩
          have hcx : code (z ⟨x, hx⟩) ∈ Set.range u := by
            rw [Finset.range_orderEmbOfFin]
            exact Finset.mem_map_of_mem _ hx₀
          obtain ⟨j, hj⟩ := hcx
          have hx_eq : x = φ (z ⟨x, hx⟩) := (hz_eq ⟨x, hx⟩).symm
          rw [hx_eq]
          have hwz : w j = z ⟨x, hx⟩ := code_injective ((hw_code j).trans hj)
          have hw_code_j : code (w j) = u j := hw_code j
          have hφw : φ (w j) = toLex (g j, (G ∘ u) j) := by
            simp only [φ, OrderEmbedding.coe_ofStrictMono, φFun, g, Function.comp_apply]
            rw [← hw_code_j]
          rw [← hwz, hφw]
          exact Finset.mem_map_of_mem _ (Finset.mem_univ j)
        · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
          exact e.prop.ge
      have hc_eq : cTuple (G ∘ u) g = c e := by
        simp only [cTuple, hu_strict, ↓reduceDIte]
        exact congrArg c he_eq.symm
      rw [← hc_eq, hmono u u.strictMono]
    exact hge ▸ Finset.mem_image_of_mem p (Finset.mem_univ g)

private theorem strictMono_fin_eq_id {k : ℕ} {b : Fin k → Fin k} (hb : StrictMono b) :
    ∀ r : Fin k, b r = r := by
  have hbij : Function.Bijective b := Finite.injective_iff_bijective.mp hb.injective
  let e : Fin k ≃o Fin k := ⟨Equiv.ofBijective b hbij, hb.le_iff_le⟩
  have hle : ∀ (φ : Fin k ≃o Fin k) (x : Fin k), x ≤ φ x := by
    intro φ x
    rcases x with ⟨m, hm⟩
    induction m with
    | zero => exact Fin.mk_le_mk.mpr (Nat.zero_le _)
    | succ m ih =>
      have hm' : m < k := Nat.lt_of_succ_lt hm
      have hlt : φ ⟨m, hm'⟩ < φ ⟨m + 1, hm⟩ := φ.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      have ihm : (⟨m, hm'⟩ : Fin k) ≤ φ ⟨m, hm'⟩ := ih hm'
      exact Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt ihm hlt))
  intro r
  have h1 : r ≤ e r := hle e r
  have h2 : e r ≤ e.symm (e r) := hle e.symm (e r)
  simp only [OrderIso.symm_apply_apply] at h2
  exact le_antisymm h2 h1

private theorem exists_mem_fst_eq_and_lt_snd {k : ℕ} {S : Set (Fin k ×ₗ ℕ)}
    (eS : S ≃o Fin k ×ₗ ℕ) (r : Fin k) (M : ℕ) :
    ∃ x ∈ S, (ofLex x).1 = r ∧ M < (ofLex x).2 := by
  classical
  let f : Fin k → ℕ → Fin k ×ₗ ℕ := fun r m ↦ (eS.symm (toLex (r, m))).1
  have hf_mono : ∀ r : Fin k, StrictMono (f r) := fun r m₁ m₂ hm ↦
    eS.symm.strictMono (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, hm⟩))
  have hf_cross : ∀ {r₁ r₂ : Fin k}, r₁ < r₂ → ∀ m₁ m₂ : ℕ, f r₁ m₁ < f r₂ m₂ :=
    fun hr m₁ m₂ ↦ eS.symm.strictMono (Prod.Lex.lt_iff.mpr (Or.inl hr))
  have hfib : ∀ r : Fin k, ∃ i : Fin k, ({m : ℕ | (ofLex (f r m)).1 = i}).Infinite := fun r ↦ by
    obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber (fun m : ℕ ↦ (ofLex (f r m)).1)
    exact ⟨i, Set.infinite_coe_iff.mp hi⟩
  let b : Fin k → Fin k := fun r ↦ (hfib r).choose
  have hb_inf : ∀ r : Fin k, ({m : ℕ | (ofLex (f r m)).1 = b r}).Infinite :=
    fun r ↦ (hfib r).choose_spec
  have hb_mono : StrictMono b := by
    intro r₁ r₂ hr
    obtain ⟨m₂, hm₂⟩ := (hb_inf r₂).nonempty
    have hle : b r₁ ≤ b r₂ := by
      obtain ⟨m₁, hm₁⟩ := (hb_inf r₁).nonempty
      have hlt : f r₁ m₁ < f r₂ m₂ := hf_cross hr m₁ m₂
      rw [← hm₁, ← hm₂]
      rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨h1, _⟩
      · exact h1.le
      · exact h1.le
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hlt_bound : ∀ m₁ ∈ ({m : ℕ | (ofLex (f r₁ m)).1 = b r₁}),
        (ofLex (f r₁ m₁)).2 < (ofLex (f r₂ m₂)).2 := by
      intro m₁ hm₁
      rcases Prod.Lex.lt_iff.mp (hf_cross hr m₁ m₂) with h1 | ⟨_, h2⟩
      · exact False.elim (ne_of_lt h1 (hm₁.trans (heq.trans hm₂.symm)))
      · exact h2
    have hf_inj : ∀ {i : Fin k} {m₁ m₂ : ℕ},
        (ofLex (f r₁ m₁)).1 = i → (ofLex (f r₁ m₂)).1 = i →
        (ofLex (f r₁ m₁)).2 = (ofLex (f r₁ m₂)).2 → m₁ = m₂ := by
      intro i m₁ m₂ hm₁ hm₂ h2
      exact (hf_mono r₁).injective (ofLex.injective (Prod.ext (hm₁.trans hm₂.symm) h2))
    let inj : {m : ℕ // (ofLex (f r₁ m)).1 = b r₁} → Fin (ofLex (f r₂ m₂)).2 :=
      fun m ↦ ⟨(ofLex (f r₁ m.1)).2, hlt_bound m.1 m.2⟩
    have hinj : Function.Injective inj := fun m₁ m₂' h_eq ↦
      Subtype.ext (hf_inj m₁.2 m₂'.2 (congrArg Fin.val h_eq))
    exact (hb_inf r₁) (Set.finite_coe_iff.mp (Finite.of_injective inj hinj))
  have hb_id : b r = r := strictMono_fin_eq_id hb_mono r
  have hAr_inf : ({m : ℕ | (ofLex (f r m)).1 = r}).Infinite := by
    simpa [hb_id] using hb_inf r
  by_contra! hleM
  let injM : {m : ℕ // (ofLex (f r m)).1 = r} → Fin (M + 1) := fun m ↦
    ⟨(ofLex (f r m.1)).2, Nat.lt_succ_of_le (hleM (f r m.1) (eS.symm _).2 m.2)⟩
  have hinjM : Function.Injective injM := fun m₁ m₂ h_eq ↦
    Subtype.ext ((hf_mono r).injective (ofLex.injective
      (Prod.ext (m₁.2.trans m₂.2.symm) (congrArg Fin.val h_eq))))
  exact hAr_inf (Set.finite_coe_iff.mp (Finite.of_injective injM hinjM))

private theorem exists_tuple_in_iso {k : ℕ} {S : Set (Fin k ×ₗ ℕ)} (eS : S ≃o Fin k ×ₗ ℕ) :
    ∀ (n : ℕ) (g : Fin n → Fin k), ∃ x : Fin n → Fin k ×ₗ ℕ,
      (∀ j, x j ∈ S) ∧ (∀ j, (ofLex (x j)).1 = g j) ∧
        StrictMono (fun j ↦ (ofLex (x j)).2)
  | 0, _ => ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i⟩
  | n + 1, g => by
    obtain ⟨x', hx'S, hx'1, hx'2⟩ := exists_tuple_in_iso eS n (Fin.init g)
    let M : ℕ := Finset.univ.sup fun j : Fin n ↦ (ofLex (x' j)).2
    obtain ⟨y, hyS, hy1, hy2⟩ := exists_mem_fst_eq_and_lt_snd eS (g (Fin.last n)) M
    refine ⟨Fin.snoc x' y, ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun i ↦ by simpa using hx'S i) j
      simpa using hyS
    · intro j
      refine Fin.lastCases ?_ (fun i ↦ by simpa [Fin.init] using hx'1 i) j
      simpa using hy1
    · intro i j hij
      induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast i' =>
          have hi' : (ofLex (x' i')).2 ≤ M :=
            Finset.le_sup (f := fun t : Fin n ↦ (ofLex (x' t)).2) (Finset.mem_univ i')
          simpa using lt_of_le_of_lt hi' hy2
      | cast j' =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (not_lt_of_ge (Fin.castSucc_lt_last j').le)
        | cast i' =>
          have hi'j' : i' < j' := Fin.castSucc_lt_castSucc_iff.mp hij
          simpa using hx'2 hi'j'

private theorem card_le_bigRamseyDegree_lexProd_fin_nat (n k : ℕ) :
    ((k ^ n : ℕ) : ℕ∞) ≤ bigRamseyDegree n (Fin k ×ₗ ℕ) := by
  let swapEmb : Fin k ×ₗ ℕ ↪ ℕ ×ₗ Fin k :=
    ⟨fun x ↦ toLex ((ofLex x).2, (ofLex x).1), fun x y hxy ↦
      ofLex.injective (Prod.ext (congrArg (fun w : ℕ ×ₗ Fin k ↦ (ofLex w).2) hxy)
        (congrArg (fun w : ℕ ×ₗ Fin k ↦ (ofLex w).1) hxy))⟩
  let c : Set.powersetCard (Fin k ×ₗ ℕ) n → Fin n → Fin k := fun e j ↦
    (ofLex (((e : Finset (Fin k ×ₗ ℕ)).map swapEmb).orderEmbOfFin
      (by rw [Finset.card_map]; exact e.prop) j)).2
  have hcard : Fintype.card (Fin n → Fin k) = k ^ n := by simp
  rw [← hcard]
  refine card_le_bigRamseyDegree_of_forall_mem_range c fun S ⟨eS⟩ g ↦ ?_
  obtain ⟨x, hxS, hx1, hx2⟩ := exists_tuple_in_iso eS n g
  have hx_inj : Function.Injective x := fun i j hij ↦
    hx2.injective (congrArg (fun w : Fin k ×ₗ ℕ ↦ (ofLex w).2) hij)
  let e : Set.powersetCard (Fin k ×ₗ ℕ) n :=
    ⟨Finset.univ.map ⟨x, hx_inj⟩, by simp⟩
  refine ⟨e, fun w hw ↦ ?_, ?_⟩
  · rcases Finset.mem_map.mp (Finset.mem_coe.mp hw) with ⟨j, _, rfl⟩
    exact hxS j
  · have hswap_mono : StrictMono (fun j : Fin n ↦ swapEmb (x j)) := fun i j hij ↦
      Prod.Lex.lt_iff.mpr (Or.inl (hx2 hij))
    let fEmb : Fin n ↪o ℕ ×ₗ Fin k := OrderEmbedding.ofStrictMono (fun j ↦ swapEmb (x j)) hswap_mono
    have hs_eq : ((e : Finset (Fin k ×ₗ ℕ)).map swapEmb) = Finset.univ.map fEmb.toEmbedding := by
      ext w
      simp [e, fEmb]
    have hemb_eq :
        ((e : Finset (Fin k ×ₗ ℕ)).map swapEmb).orderEmbOfFin
          (by rw [Finset.card_map]; exact e.prop) = fEmb := by
      refine (Finset.orderEmbOfFin_unique' (by rw [Finset.card_map]; exact e.prop) fun j ↦ ?_).symm
      rw [hs_eq]
      exact Finset.mem_map_of_mem _ (Finset.mem_univ j)
    funext j
    simp only [c, hemb_eq]
    dsimp only [fEmb, swapEmb, OrderEmbedding.coe_ofStrictMono, Function.Embedding.coeFn_mk]
    exact hx1 j

/-- For all `n, k : ℕ`, `Fin k ×ₗ ℕ` has big Ramsey bound `k ^ n` for `n`-element subsets. -/
theorem hasBigRamseyBound_lexProd_fin_nat (n k : ℕ) :
    HasBigRamseyBound (Fin k ×ₗ ℕ) n (k ^ n) := by
  cases n with
  | zero => simpa using hasBigRamseyBound_zero_left (Fin k ×ₗ ℕ)
  | succ m =>
    cases k with
    | zero =>
      have : IsEmpty (Fin 0 ×ₗ ℕ) := ⟨fun x ↦ Fin.elim0 (ofLex x).1⟩
      have heq : Fin 0 ×ₗ ℕ ≃ Fin 0 :=
        ⟨fun x ↦ Fin.elim0 (ofLex x).1, fun y ↦ Fin.elim0 y,
          fun x ↦ Fin.elim0 (ofLex x).1, fun y ↦ Fin.elim0 y⟩
      rw [← bigRamseyDegree_le_natCast_iff, bigRamseyDegree_of_finite, Nat.card_congr heq,
        Nat.card_fin]
      simp
    | succ k' => exact hasBigRamseyBound_lexProd_fin_nat_pos (m + 1) (Nat.succ_pos k')

/-- The big Ramsey degree of `n`-element subsets of `Fin k ×ₗ ℕ` is `k ^ n`. -/
@[simp]
theorem bigRamseyDegree_lexProd_fin_nat (n k : ℕ) :
    bigRamseyDegree n (Fin k ×ₗ ℕ) = ((k ^ n : ℕ) : ℕ∞) :=
  le_antisymm (bigRamseyDegree_le_natCast_iff.mpr (hasBigRamseyBound_lexProd_fin_nat n k))
    (card_le_bigRamseyDegree_lexProd_fin_nat n k)

end LexProdFinNat

end Order

namespace Ordinal

open _root_.Ordinal

universe u

section OmegaIso

/-- Canonical order isomorphism from `Set.Iio (ω : Ordinal.{u})` to `ℕ`. -/
@[expose]
noncomputable def iioOmega0OrderIso : Set.Iio (ω : Ordinal.{u}) ≃o ℕ where
  toFun x := x.1.card.toNat
  invFun m := ⟨(m : Ordinal.{u}), natCast_lt_omega0 m⟩
  left_inv x := by
    obtain ⟨m, hm⟩ := lt_omega0.mp x.2
    exact Subtype.ext (by simp [hm])
  right_inv m := by simp
  map_rel_iff' := by
    intro x y
    obtain ⟨m, hm⟩ := lt_omega0.mp x.2
    obtain ⟨n, hn⟩ := lt_omega0.mp y.2
    change (x.1.card.toNat ≤ y.1.card.toNat) ↔ x.1 ≤ y.1
    simp [hm, hn]

@[simp, grind =]
theorem iioOmega0OrderIso_apply (x : Set.Iio (ω : Ordinal.{u})) :
    iioOmega0OrderIso x = x.1.card.toNat :=
  rfl

@[simp, grind =]
theorem iioOmega0OrderIso_symm_apply (m : ℕ) :
    (iioOmega0OrderIso.symm m : Ordinal.{u}) = (m : Ordinal.{u}) :=
  rfl

private theorem strictMono_omega0_mul_add (k : ℕ) :
    StrictMono (fun y : Fin k ×ₗ ℕ ↦
      ω * ((ofLex y).1.1 : Ordinal.{u}) + ((ofLex y).2 : Ordinal.{u})) := by
  intro y₁ y₂ hy
  rcases Prod.Lex.lt_iff.mp hy with h1 | ⟨h1, h2⟩
  · have hlt1 : ω * ((ofLex y₁).1.1 : Ordinal.{u}) + ((ofLex y₁).2 : Ordinal.{u}) <
        ω * ((ofLex y₁).1.1 : Ordinal.{u}) + ω :=
      (add_lt_add_iff_left _).mpr (natCast_lt_omega0 (ofLex y₁).2)
    have h2eq : ω * ((ofLex y₁).1.1 : Ordinal.{u}) + ω =
        ω * (((ofLex y₁).1.1 + 1 : ℕ) : Ordinal.{u}) := by
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    have h3le : ω * (((ofLex y₁).1.1 + 1 : ℕ) : Ordinal.{u}) ≤
        ω * ((ofLex y₂).1.1 : Ordinal.{u}) :=
      mul_le_mul_right (Nat.cast_le.mpr h1) ω
    exact lt_of_lt_of_le (h2eq ▸ hlt1) (h3le.trans le_self_add)
  · have h1' : (ofLex y₁).1.1 = (ofLex y₂).1.1 := congrArg Fin.val h1
    dsimp only
    rw [h1']
    exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr h2)

private theorem omega0_mul_div_add_mod {k : ℕ} (x : Set.Iio (ω * (k : Ordinal.{u}))) :
    ω * ((x.1 / ω).card.toNat : Ordinal.{u}) + ((x.1 % ω).card.toNat : Ordinal.{u}) = x.1 := by
  have hdiv : x.1 / ω < ω :=
    ((lt_mul_iff_div_lt omega0_ne_zero).mp x.2).trans (natCast_lt_omega0 k)
  obtain ⟨q, hq⟩ := lt_omega0.mp hdiv
  obtain ⟨r, hr⟩ := lt_omega0.mp (mod_lt x.1 omega0_ne_zero)
  simp only [hq, hr, card_nat, Cardinal.toNat_natCast]
  rw [← hq, ← hr]
  exact div_add_mod x.1 ω

/-- Canonical order isomorphism from `Set.Iio (ω * (k : Ordinal.{u}))` to `Fin k ×ₗ ℕ`. -/
@[expose]
noncomputable def iioOmega0MulNatCastOrderIso (k : ℕ) :
    Set.Iio (ω * (k : Ordinal.{u})) ≃o Fin k ×ₗ ℕ where
  toFun x := toLex
    (⟨(x.1 / ω).card.toNat, by
      have hdiv : x.1 / ω < (k : Ordinal.{u}) := (lt_mul_iff_div_lt omega0_ne_zero).mp x.2
      obtain ⟨q, hq⟩ := lt_omega0.mp (hdiv.trans (natCast_lt_omega0 k))
      simpa [hq] using Nat.cast_lt.mp (hq ▸ hdiv)⟩,
     (x.1 % ω).card.toNat)
  invFun y :=
    ⟨ω * ((ofLex y).1.1 : Ordinal.{u}) + ((ofLex y).2 : Ordinal.{u}), by
      have h1 := (add_lt_add_iff_left (ω * ((ofLex y).1.1 : Ordinal.{u}))).mpr
        (natCast_lt_omega0 (ofLex y).2)
      have h2 : ω * ((ofLex y).1.1 : Ordinal.{u}) + ω ≤ ω * (k : Ordinal.{u}) := by
        simpa [Nat.cast_add, mul_add] using mul_le_mul_right (Nat.cast_le.mpr (ofLex y).1.2) ω
      exact h1.trans_le h2⟩
  left_inv x := by exact Subtype.ext (omega0_mul_div_add_mod x)
  right_inv y := by
    apply ofLex.injective
    have hm : ((ofLex y).2 : Ordinal.{u}) < ω := natCast_lt_omega0 _
    have hdiv : (ω * ((ofLex y).1.1 : Ordinal.{u}) + ((ofLex y).2 : Ordinal.{u})) / ω =
        ((ofLex y).1.1 : Ordinal.{u}) := by
      rw [mul_add_div _ omega0_ne_zero, div_eq_zero_of_lt hm, add_zero]
    have hmod : (ω * ((ofLex y).1.1 : Ordinal.{u}) + ((ofLex y).2 : Ordinal.{u})) % ω =
        ((ofLex y).2 : Ordinal.{u}) := by
      rw [mul_add_mod_self, mod_eq_of_lt hm]
    ext
    · change ((ω * ((ofLex y).1.1 : Ordinal.{u}) + ((ofLex y).2 : Ordinal.{u})) / ω).card.toNat =
          (ofLex y).1.1
      simp [hdiv]
    · change ((ω * ((ofLex y).1.1 : Ordinal.{u}) + ((ofLex y).2 : Ordinal.{u})) % ω).card.toNat =
          (ofLex y).2
      simp [hmod]
  map_rel_iff' := by
    intro x₁ x₂
    have hf : StrictMono (fun y : Fin k ×ₗ ℕ ↦
        ω * ((ofLex y).1.1 : Ordinal.{u}) + ((ofLex y).2 : Ordinal.{u})) :=
      strictMono_omega0_mul_add k
    rw [← hf.le_iff_le]
    dsimp only [Equiv.coe_fn_mk]
    simp only [ofLex_toLex, omega0_mul_div_add_mod x₁, omega0_mul_div_add_mod x₂]
    exact Subtype.coe_le_coe

@[simp, grind =]
theorem iioOmega0MulNatCastOrderIso_apply (k : ℕ) (x : Set.Iio (ω * (k : Ordinal.{u}))) :
    iioOmega0MulNatCastOrderIso k x =
      toLex (⟨(x.1 / ω).card.toNat, by
        have hdiv : x.1 / ω < (k : Ordinal.{u}) := (lt_mul_iff_div_lt omega0_ne_zero).mp x.2
        obtain ⟨q, hq⟩ := lt_omega0.mp (hdiv.trans (natCast_lt_omega0 k))
        simpa [hq] using Nat.cast_lt.mp (hq ▸ hdiv)⟩, (x.1 % ω).card.toNat) :=
  rfl

@[simp, grind =]
theorem iioOmega0MulNatCastOrderIso_symm_apply (k : ℕ) (y : Fin k ×ₗ ℕ) :
    ((iioOmega0MulNatCastOrderIso k).symm y : Ordinal.{u}) =
      ω * ((ofLex y).1.1 : Ordinal.{u}) + ((ofLex y).2 : Ordinal.{u}) :=
  rfl

end OmegaIso

section BigRamsey

/-- The big Ramsey degree of `n`-element subsets of `Set.Iio (ω : Ordinal.{u})` is `1`. -/
@[simp]
theorem bigRamseyDegree_Iio_omega0 (n : ℕ) :
    Order.bigRamseyDegree n (Set.Iio (ω : Ordinal.{u})) = 1 := by
  rw [Order.bigRamseyDegree_congr iioOmega0OrderIso.{u} n, Nat.bigRamseyDegree_eq_one]

/-- The big Ramsey degree of `n`-element subsets of `(ω : Ordinal.{u}).ToType` is `1`. -/
@[simp]
theorem bigRamseyDegree_toType_omega0 (n : ℕ) :
    Order.bigRamseyDegree n (ω : Ordinal.{u}).ToType = 1 := by
  rw [Order.bigRamseyDegree_congr (_root_.Ordinal.ToType.mk.symm.trans iioOmega0OrderIso.{u}) n,
    Nat.bigRamseyDegree_eq_one]

/-- The big Ramsey degree of `n`-element subsets of `Set.Iio (ω * (k : Ordinal.{u}))` equals
`k ^ n`. -/
@[simp]
theorem bigRamseyDegree_Iio_omega0_mul_natCast (n k : ℕ) :
    Order.bigRamseyDegree n (Set.Iio (ω * (k : Ordinal.{u}))) = ((k ^ n : ℕ) : ℕ∞) := by
  rw [Order.bigRamseyDegree_congr (iioOmega0MulNatCastOrderIso.{u} k) n,
    Order.bigRamseyDegree_lexProd_fin_nat]

/-- The big Ramsey degree of `n`-element subsets of `(ω * (k : Ordinal.{u})).ToType` equals
`k ^ n`. -/
@[simp]
theorem bigRamseyDegree_toType_omega0_mul_natCast (n k : ℕ) :
    Order.bigRamseyDegree n (ω * (k : Ordinal.{u})).ToType = ((k ^ n : ℕ) : ℕ∞) := by
  rw [Order.bigRamseyDegree_congr
    (_root_.Ordinal.ToType.mk.symm.trans (iioOmega0MulNatCastOrderIso.{u} k)) n,
    Order.bigRamseyDegree_lexProd_fin_nat]

end BigRamsey

end Ordinal

end PaperLib
