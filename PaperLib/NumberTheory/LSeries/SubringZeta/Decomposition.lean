module

public import PaperLib.NumberTheory.LSeries.SubringZeta.CompositionCount
public import PaperLib.NumberTheory.LSeries.SubringZeta.CoordSplit

import PaperLib.NumberTheory.LSeries.SubringZeta.LeadingFamilies
import Mathlib.Tactic.Ring

/-!
# Prime-Power Direct-Product Decomposition, Liu's Recurrence, and Low-Exponent Counts

This module combines the idempotent indicator lifting and coordinate-splitting ring isomorphism
from `CoordSplit` with the irreducible subring counts from `CompositionCount` and `LeadingFamilies`
to establish Liu's prime-power decomposition bijection, multiplicative recurrence, and closed-form
formulas for $f_n(p)$ and $f_n(p^2)$:

1. **Prime-power splitting bijection (`NumberTheory.subringPrimePowEquiv`)**: unital subrings
   $S \le \mathbb{Z}^{n+1}$ of additive index $p^e$ correspond bijectively to tuples
   $(C, i, S_1, S_2)$ where $0 \in C \subseteq \mathrm{Fin}\ (n + 1)$, $0 \le i \le e$,
   $S_1 \le \mathbb{Z}^{|C|}$ is irreducible at $p$ of index $p^i$, and
   $S_2 \le \mathbb{Z}^{n+1-|C|}$ has index $p^{e-i}$.
2. **Liu's multiplicative recurrence (`NumberTheory.subringCount_prime_pow_rec`)**: for $n \ge 1$,
   $$f_n(p^e) = \sum_{i=0}^{e} \sum_{j=1}^{n} \binom{n - 1}{j - 1} f_{n-j}(p^{e-i}) g_j(p^i).$$
3. **Closed-form low-exponent evaluations**: $f_n(p) = \binom{n}{2}$,
   $f_n(p^2) = \binom{n}{2} + \binom{n}{3} + 3\binom{n}{4}$, and concrete evaluations
   $f_3(2) = 3$, $f_3(4) = 4$, and $f_4(4) = 13$.

## Main declarations

* `NumberTheory.primePowIndexExp`, `NumberTheory.primePowIndexExp_spec`,
  `NumberTheory.subringPrimePowEquiv`, `NumberTheory.subringPrimePowEquiv_apply_subset`,
  `NumberTheory.subringPrimePowEquiv_symm_apply`.
* `NumberTheory.subringCount_prime_pow_rec`.
* `NumberTheory.subringCount_prime_eq_choose`, `NumberTheory.subringCount_prime_sq_eq`,
  `NumberTheory.subringCount_low_exp_example`.
-/

@[expose] public section

namespace NumberTheory

section SplittingEquiv

/-- Canonical exponent `i : Fin (e + 1)` realizing `d = p ^ i.val` whenever `d ∣ p ^ e` for
prime `p`. -/
noncomputable def primePowIndexExp {p : ℕ} (hp : p.Prime) {e d : ℕ} (hdvd : d ∣ p ^ e) :
    Fin (e + 1) :=
  ⟨((Nat.dvd_prime_pow hp).mp hdvd).choose,
    Nat.lt_succ_of_le ((Nat.dvd_prime_pow hp).mp hdvd).choose_spec.1⟩

/-- Specification of `NumberTheory.primePowIndexExp`: `d = p ^ (primePowIndexExp hp hdvd).val`. -/
lemma primePowIndexExp_spec {p : ℕ} (hp : p.Prime) {e d : ℕ} (hdvd : d ∣ p ^ e) :
    d = p ^ (primePowIndexExp hp hdvd).val :=
  ((Nat.dvd_prime_pow hp).mp hdvd).choose_spec.2

/-- Dependent-sigma extensionality helper for `NumberTheory.subringPrimePowEquiv`. -/
lemma sigma_decomp_ext {n p e : ℕ}
    {C₁ C₂ : {C : Finset (Fin (n + 1)) // 0 ∈ C}}
    {i₁ i₂ : Fin (e + 1)}
    {P₁ : {S₁ : Subring (Fin C₁.1.card → ℤ) //
        S₁.toAddSubgroup.index = p ^ i₁.val ∧ S₁.IsIrreducible p} ×
      {S₂ : Subring (Fin (n + 1 - C₁.1.card) → ℤ) //
        S₂.toAddSubgroup.index = p ^ (e - i₁.val)}}
    {P₂ : {S₁ : Subring (Fin C₂.1.card → ℤ) //
        S₁.toAddSubgroup.index = p ^ i₂.val ∧ S₁.IsIrreducible p} ×
      {S₂ : Subring (Fin (n + 1 - C₂.1.card) → ℤ) //
        S₂.toAddSubgroup.index = p ^ (e - i₂.val)}}
    (hC : C₁.1 = C₂.1) (hi : i₁ = i₂)
    (h1 : ∀ x : Fin C₂.1.card → ℤ,
      (fun t : Fin C₁.1.card ↦ x (t.cast (congrArg Finset.card hC))) ∈ P₁.1.1 ↔ x ∈ P₂.1.1)
    (h2 : ∀ x : Fin (n + 1 - C₂.1.card) → ℤ,
      (fun t : Fin (n + 1 - C₁.1.card) ↦
        x (t.cast (congrArg (fun D : Finset (Fin (n + 1)) ↦ n + 1 - D.card) hC))) ∈ P₁.2.1 ↔
        x ∈ P₂.2.1) :
    (⟨C₁, i₁, P₁⟩ : Σ (C : {C : Finset (Fin (n + 1)) // 0 ∈ C}) (i : Fin (e + 1)),
      {S₁ : Subring (Fin C.1.card → ℤ) //
        S₁.toAddSubgroup.index = p ^ i.val ∧ S₁.IsIrreducible p} ×
      {S₂ : Subring (Fin (n + 1 - C.1.card) → ℤ) //
        S₂.toAddSubgroup.index = p ^ (e - i.val)}) = ⟨C₂, i₂, P₂⟩ := by
  rcases C₁ with ⟨C₁v, hC₁⟩
  rcases C₂ with ⟨C₂v, hC₂⟩
  dsimp only at hC
  subst hC
  subst hi
  have hP : P₁ = P₂ := Prod.ext (Subtype.ext (SetLike.ext h1)) (Subtype.ext (SetLike.ext h2))
  rw [hP]

/-- **Coordinate-subset splitting bijection**: for prime `p` and `n, e : ℕ`, unital subrings
`S : Subring (Fin (n + 1) → ℤ)` of additive index `p ^ e` are in canonical bijection with tuples
`(C, i, S₁, S₂)` where `C` is a coordinate subset containing `0`, `i ≤ e`, `S₁` is an irreducible
subring of `Fin C.card → ℤ` of index `p ^ i`, and `S₂` is a subring of `Fin (n + 1 - C.card) → ℤ`
of index `p ^ (e - i)`. -/
noncomputable def subringPrimePowEquiv {p : ℕ} (hp : p.Prime) (n e : ℕ) :
    {S : Subring (Fin (n + 1) → ℤ) // S.toAddSubgroup.index = p ^ e} ≃
      Σ (C : {C : Finset (Fin (n + 1)) // 0 ∈ C}) (i : Fin (e + 1)),
        {S₁ : Subring (Fin C.1.card → ℤ) //
          S₁.toAddSubgroup.index = p ^ i.val ∧ S₁.IsIrreducible p} ×
        {S₂ : Subring (Fin (n + 1 - C.1.card) → ℤ) //
          S₂.toAddSubgroup.index = p ^ (e - i.val)} where
  toFun S :=
    let C := S.1.headCoordClass p
    let f := ringSplitEquiv C
    let T := S.1.map f.toRingHom
    let R₁ := Fin C.card → ℤ
    let R₂ := Fin (n + 1 - C.card) → ℤ
    let S₁ := T.map (RingHom.fst R₁ R₂)
    let S₂ := T.map (RingHom.snd R₁ R₂)
    have h10 : (1, 0) ∈ T := by
      refine ⟨f.symm (1, 0), ?_, f.apply_symm_apply (1, 0)⟩
      rw [ringSplitEquiv_symm_one_zero]
      exact S.1.indicator_headCoordClass_mem hp S.2
    have hT_eq : T = S₁.prod S₂ := subring_prod_eq_of_one_zero_mem h10
    have hidx_T : T.toAddSubgroup.index = p ^ e := by
      have hmap : T.toAddSubgroup = S.1.toAddSubgroup.map f.toRingHom.toAddMonoidHom := rfl
      rw [hmap, AddSubgroup.index_map_of_bijective f.bijective, S.2]
    have hidx_prod : S₁.toAddSubgroup.index * S₂.toAddSubgroup.index = p ^ e := by
      have hto : T.toAddSubgroup = S₁.toAddSubgroup.prod S₂.toAddSubgroup :=
        congrArg Subring.toAddSubgroup hT_eq
      rw [← hidx_T, hto, AddSubgroup.index_prod]
    have hdvd₁ : S₁.toAddSubgroup.index ∣ p ^ e := ⟨S₂.toAddSubgroup.index, hidx_prod.symm⟩
    let i : Fin (e + 1) := primePowIndexExp hp hdvd₁
    have hidx₁ : S₁.toAddSubgroup.index = p ^ i.val := primePowIndexExp_spec hp hdvd₁
    have hidx₂ : S₂.toAddSubgroup.index = p ^ (e - i.val) := by
      have hi_le : i.val ≤ e := Nat.le_of_lt_succ i.isLt
      have hpow : p ^ i.val * p ^ (e - i.val) = p ^ e := by
        rw [← pow_add, Nat.add_sub_of_le hi_le]
      rw [hidx₁, ← hpow] at hidx_prod
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i.val) hidx_prod
    have hIrr : S₁.IsIrreducible p := by
      rw [Subring.isIrreducible_iff]
      rintro y ⟨w, ⟨z, hzS, rfl⟩, rfl⟩ r₁ r₂
      change ((f z).1 r₁ : ZMod p) = ((f z).1 r₂ : ZMod p)
      rw [ringSplitEquiv_apply_fst, ringSplitEquiv_apply_fst]
      have hr₁ : coordSplitEquiv C (Sum.inl r₁) ∈ C := coordSplitEquiv_inl_mem C r₁
      have hr₂ : coordSplitEquiv C (Sum.inl r₂) ∈ C := coordSplitEquiv_inl_mem C r₂
      have heqv := Subring.coordRel_equivalence p S.1
      exact heqv.trans (heqv.symm (Subring.mem_headCoordClass.mp hr₁))
        (Subring.mem_headCoordClass.mp hr₂) z hzS
    ⟨⟨C, S.1.zero_mem_headCoordClass p⟩, i, ⟨S₁, hidx₁, hIrr⟩, ⟨S₂, hidx₂⟩⟩
  invFun x :=
    let C := x.1.1
    let f := ringSplitEquiv C
    let S := (x.2.2.1.1.prod x.2.2.2.1).comap f.toRingHom
    have hidx : S.toAddSubgroup.index = p ^ e := by
      have hcomap : S.toAddSubgroup =
          (x.2.2.1.1.toAddSubgroup.prod x.2.2.2.1.toAddSubgroup).comap
            f.toRingHom.toAddMonoidHom :=
        rfl
      rw [hcomap, AddSubgroup.index_comap_of_surjective _ f.surjective, AddSubgroup.index_prod,
        x.2.2.1.2.1, x.2.2.2.2, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ x.2.1.isLt)]
    ⟨S, hidx⟩
  left_inv S := by
    ext x
    dsimp only
    let C := S.1.headCoordClass p
    let f := ringSplitEquiv C
    let T := S.1.map f.toRingHom
    let R₁ := Fin C.card → ℤ
    let R₂ := Fin (n + 1 - C.card) → ℤ
    have h10 : (1, 0) ∈ T := by
      refine ⟨f.symm (1, 0), ?_, f.apply_symm_apply (1, 0)⟩
      rw [ringSplitEquiv_symm_one_zero]
      exact S.1.indicator_headCoordClass_mem hp S.2
    have hT_eq : T = (T.map (RingHom.fst R₁ R₂)).prod (T.map (RingHom.snd R₁ R₂)) :=
      subring_prod_eq_of_one_zero_mem h10
    change f x ∈ (T.map (RingHom.fst R₁ R₂)).prod (T.map (RingHom.snd R₁ R₂)) ↔ x ∈ S.1
    rw [← hT_eq]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ f.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  right_inv := fun ⟨⟨C, h0C⟩, i, ⟨S₁, hi₁, hIrr₁⟩, ⟨S₂, hi₂⟩⟩ ↦ by
    dsimp only
    let f := ringSplitEquiv C
    let S := (S₁.prod S₂).comap f.toRingHom
    have hC : S.headCoordClass p = C := by
      ext k
      rw [Subring.mem_headCoordClass, Subring.coordRel_iff]
      constructor
      · intro hk
        by_contra hkC
        have h10_mem : f.symm (1, 0) ∈ S := by
          change f (f.symm (1, 0)) ∈ S₁.prod S₂
          rw [f.apply_symm_apply, Subring.mem_prod]
          exact ⟨S₁.one_mem, S₂.zero_mem⟩
        have h0k := hk (f.symm (1, 0)) h10_mem
        rw [ringSplitEquiv_symm_one_zero] at h0k
        have h0' : ((if (0 : Fin (n + 1)) ∈ C then (1 : ℤ) else 0 : ℤ) : ZMod p) = 1 := by
          simp [h0C]
        have hk' : ((if k ∈ C then (1 : ℤ) else 0 : ℤ) : ZMod p) = 0 := by simp [hkC]
        rw [h0', hk'] at h0k
        have hFact : Fact p.Prime := ⟨hp⟩
        exact one_ne_zero h0k
      · intro hk x hx
        have hx1 : (f x).1 ∈ S₁ := (Subring.mem_prod.mp hx).1
        obtain ⟨t₀, ht₀⟩ := (coordSplitEquiv_symm_mem_iff C 0).mpr h0C
        obtain ⟨tk, htk⟩ := (coordSplitEquiv_symm_mem_iff C k).mpr hk
        have h0_eq : coordSplitEquiv C (Sum.inl t₀) = 0 := by
          simpa using congrArg (coordSplitEquiv C) ht₀.symm
        have hk_eq : coordSplitEquiv C (Sum.inl tk) = k := by
          simpa using congrArg (coordSplitEquiv C) htk.symm
        have hrel := Subring.isIrreducible_iff.mp hIrr₁ (f x).1 hx1 t₀ tk
        simpa [f, h0_eq, hk_eq] using hrel
    have h1 : ∀ y : Fin C.card → ℤ,
        (fun t : Fin (S.headCoordClass p).card ↦ y (t.cast (congrArg Finset.card hC))) ∈
          (S.map (ringSplitEquiv (S.headCoordClass p)).toRingHom).map (RingHom.fst _ _) ↔
          y ∈ S₁ := by
      intro y
      rw [Subring.map_map]
      constructor
      · rintro ⟨z, hzS, hzy⟩
        have hz_prod : f z ∈ S₁.prod S₂ := hzS
        have hz1 : (f z).1 ∈ S₁ := (Subring.mem_prod.mp hz_prod).1
        have heq : (f z).1 = y := by
          ext t
          have ht := congrFun hzy (t.cast (congrArg Finset.card hC.symm))
          change ((ringSplitEquiv (S.headCoordClass p) z).1
            (t.cast (congrArg Finset.card hC.symm))) = _ at ht
          rw [ringSplitEquiv_apply_fst,
            coordSplitEquiv_inl_congr hC (t.cast (congrArg Finset.card hC.symm))] at ht
          simpa [f] using ht
        exact heq ▸ hz1
      · intro hy
        refine ⟨f.symm (y, 0), ?_, ?_⟩
        · change f (f.symm (y, 0)) ∈ S₁.prod S₂
          rw [f.apply_symm_apply, Subring.mem_prod]
          exact ⟨hy, S₂.zero_mem⟩
        · ext t
          change (ringSplitEquiv (S.headCoordClass p) (f.symm (y, 0))).1 t =
            y (t.cast (congrArg Finset.card hC))
          rw [ringSplitEquiv_apply_fst, coordSplitEquiv_inl_congr hC t,
            ← ringSplitEquiv_apply_fst C (f.symm (y, 0)) (t.cast (congrArg Finset.card hC))]
          change (f (f.symm (y, 0))).1 (t.cast (congrArg Finset.card hC)) = _
          rw [f.apply_symm_apply]
    have h2 : ∀ y : Fin (n + 1 - C.card) → ℤ,
        (fun t : Fin (n + 1 - (S.headCoordClass p).card) ↦
          y (t.cast (congrArg (fun D : Finset (Fin (n + 1)) ↦ n + 1 - D.card) hC))) ∈
          (S.map (ringSplitEquiv (S.headCoordClass p)).toRingHom).map (RingHom.snd _ _) ↔
          y ∈ S₂ := by
      intro y
      rw [Subring.map_map]
      constructor
      · rintro ⟨z, hzS, hzy⟩
        have hz_prod : f z ∈ S₁.prod S₂ := hzS
        have hz2 : (f z).2 ∈ S₂ := (Subring.mem_prod.mp hz_prod).2
        have heq : (f z).2 = y := by
          ext t
          have ht := congrFun hzy
            (t.cast (congrArg (fun D : Finset (Fin (n + 1)) ↦ n + 1 - D.card) hC.symm))
          change ((ringSplitEquiv (S.headCoordClass p) z).2
            (t.cast (congrArg (fun D : Finset (Fin (n + 1)) ↦ n + 1 - D.card) hC.symm))) =
            _ at ht
          rw [ringSplitEquiv_apply_snd, coordSplitEquiv_inr_congr hC
            (t.cast (congrArg (fun D : Finset (Fin (n + 1)) ↦ n + 1 - D.card) hC.symm))] at ht
          simpa [f] using ht
        exact heq ▸ hz2
      · intro hy
        refine ⟨f.symm (0, y), ?_, ?_⟩
        · change f (f.symm (0, y)) ∈ S₁.prod S₂
          rw [f.apply_symm_apply, Subring.mem_prod]
          exact ⟨S₁.zero_mem, hy⟩
        · ext t
          change (ringSplitEquiv (S.headCoordClass p) (f.symm (0, y))).2 t =
            y (t.cast (congrArg (fun D : Finset (Fin (n + 1)) ↦ n + 1 - D.card) hC))
          rw [ringSplitEquiv_apply_snd, coordSplitEquiv_inr_congr hC t,
            ← ringSplitEquiv_apply_snd C (f.symm (0, y))
              (t.cast (congrArg (fun D : Finset (Fin (n + 1)) ↦ n + 1 - D.card) hC))]
          change (f (f.symm (0, y))).2
            (t.cast (congrArg (fun D : Finset (Fin (n + 1)) ↦ n + 1 - D.card) hC)) = _
          rw [f.apply_symm_apply]
    let eCast : (Fin C.card → ℤ) ≃+* (Fin (S.headCoordClass p).card → ℤ) :=
      RingEquiv.piCongrLeft (fun _ ↦ ℤ)
        (Fin.castOrderIso (congrArg Finset.card hC.symm)).toEquiv
    have hmap_cast :
        (S.map (ringSplitEquiv (S.headCoordClass p)).toRingHom).map (RingHom.fst _ _) =
          S₁.map eCast.toRingHom := by
      ext z
      change z ∈ (S.map (ringSplitEquiv (S.headCoordClass p)).toRingHom).map (RingHom.fst _ _) ↔
        z ∈ S₁.map (eCast : (Fin C.card → ℤ) →+* (Fin (S.headCoordClass p).card → ℤ))
      rw [Subring.mem_map_equiv]
      have hsymm : eCast.symm z = fun t ↦ z (t.cast (congrArg Finset.card hC.symm)) := rfl
      rw [hsymm, ← h1]
      have heq : (fun t : Fin (S.headCoordClass p).card ↦
          z ((t.cast (congrArg Finset.card hC)).cast (congrArg Finset.card hC.symm))) = z := by
        ext t
        rfl
      rw [heq]
    have hidx_eq : ((S.map (ringSplitEquiv (S.headCoordClass p)).toRingHom).map
        (RingHom.fst _ _)).toAddSubgroup.index = S₁.toAddSubgroup.index := by
      have hsub_map : ((S.map (ringSplitEquiv (S.headCoordClass p)).toRingHom).map
          (RingHom.fst _ _)).toAddSubgroup =
          S₁.toAddSubgroup.map eCast.toRingHom.toAddMonoidHom :=
        congrArg Subring.toAddSubgroup hmap_cast
      rw [hsub_map, AddSubgroup.index_map_of_bijective eCast.bijective]
    refine sigma_decomp_ext hC ?_ h1 h2
    refine Fin.ext (Nat.pow_right_injective hp.two_le ?_)
    dsimp only
    rw [← primePowIndexExp_spec hp, hidx_eq, hi₁]

/-- The coordinate subset returned by `NumberTheory.subringPrimePowEquiv` is
`S.1.headCoordClass p`. -/
@[simp]
theorem subringPrimePowEquiv_apply_subset {p : ℕ} (hp : p.Prime) (n e : ℕ)
    (S : {S : Subring (Fin (n + 1) → ℤ) // S.toAddSubgroup.index = p ^ e}) :
    ((subringPrimePowEquiv hp n e S).1 : Finset (Fin (n + 1))) = S.1.headCoordClass p :=
  rfl

/-- Inverse evaluation of `NumberTheory.subringPrimePowEquiv` reconstructs the subring as the
preimage of `S₁.prod S₂` along `NumberTheory.ringSplitEquiv C.1`. -/
@[simp]
theorem subringPrimePowEquiv_symm_apply {p : ℕ} (hp : p.Prime) (n e : ℕ)
    (x : Σ (C : {C : Finset (Fin (n + 1)) // 0 ∈ C}) (i : Fin (e + 1)),
      {S₁ : Subring (Fin C.1.card → ℤ) //
        S₁.toAddSubgroup.index = p ^ i.val ∧ S₁.IsIrreducible p} ×
      {S₂ : Subring (Fin (n + 1 - C.1.card) → ℤ) //
        S₂.toAddSubgroup.index = p ^ (e - i.val)}) :
    ((subringPrimePowEquiv hp n e).symm x).1 =
      (x.2.2.1.1.prod x.2.2.2.1).comap (ringSplitEquiv x.1.1).toRingHom :=
  rfl

end SplittingEquiv

section Recurrence

private lemma card_headCoordSubsets (m j : ℕ) (hj1 : 1 ≤ j) :
    ((Finset.univ.filter (fun C : Finset (Fin (m + 1)) ↦ 0 ∈ C)).filter
      (fun C ↦ C.card = j)).card = m.choose (j - 1) := by
  have heq : ((Finset.univ.filter (fun C : Finset (Fin (m + 1)) ↦ 0 ∈ C)).filter
        (fun C ↦ C.card = j)).card =
      ((Finset.univ.erase (0 : Fin (m + 1))).powersetCard (j - 1)).card := by
    refine Finset.card_bij (fun C _ ↦ C.erase 0) ?_ ?_ ?_
    · intro C hC
      rw [Finset.mem_filter, Finset.mem_filter] at hC
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset_erase 0 (Finset.subset_univ C),
        by rw [Finset.card_erase_of_mem hC.1.2, hC.2]⟩
    · intro C₁ hC₁ C₂ hC₂ h_er
      rw [Finset.mem_filter, Finset.mem_filter] at hC₁ hC₂
      rw [← Finset.insert_erase hC₁.1.2, h_er, Finset.insert_erase hC₂.1.2]
    · intro D hD
      rw [Finset.mem_powersetCard, Finset.subset_iff] at hD
      have h0D : (0 : Fin (m + 1)) ∉ D := fun h0 ↦ by
        have := hD.1 h0
        simp at this
      refine ⟨insert 0 D, ?_, Finset.erase_insert h0D⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, Finset.mem_insert_self 0 D⟩,
        by rw [Finset.card_insert_of_notMem h0D, hD.2]; omega⟩
  rw [heq, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_fin, Nat.add_sub_cancel]

/-- **Liu's multiplicative recurrence**: for prime `p`, dimension `n ≥ 1`, and exponent `e : ℕ`,
$$f_n(p^e) = \sum_{i=0}^{e} \sum_{j=1}^{n} \binom{n - 1}{j - 1} f_{n - j}(p^{e - i}) g_j(p^i).$$
-/
theorem subringCount_prime_pow_rec {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) (e : ℕ) :
    subringCount n (p ^ e) =
      ∑ i ∈ Finset.range (e + 1), ∑ j ∈ Finset.Icc 1 n,
        Nat.choose (n - 1) (j - 1) * subringCount (n - j) (p ^ (e - i)) *
          irredSubringCount p j i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 1 - 1 = m from rfl, subringCount_eq_natCard (pow_pos hp.pos e),
    Nat.card_congr (subringPrimePowEquiv hp m e)]
  have : ∀ (C : {C : Finset (Fin (m + 1)) // 0 ∈ C}) (i : Fin (e + 1)),
      Finite {S₁ : Subring (Fin C.1.card → ℤ) //
        S₁.toAddSubgroup.index = p ^ i.val ∧ S₁.IsIrreducible p} :=
    fun C i ↦ finite_irredSubring_index_eq hp C.1.card i.val
  have : ∀ (C : {C : Finset (Fin (m + 1)) // 0 ∈ C}) (i : Fin (e + 1)),
      Finite {S₂ : Subring (Fin (m + 1 - C.1.card) → ℤ) //
        S₂.toAddSubgroup.index = p ^ (e - i.val)} :=
    fun C i ↦ finite_subring_index_eq _ (pow_pos hp.pos _)
  have : ∀ (C : {C : Finset (Fin (m + 1)) // 0 ∈ C}) (i : Fin (e + 1)),
      Fintype {S₁ : Subring (Fin C.1.card → ℤ) //
        S₁.toAddSubgroup.index = p ^ i.val ∧ S₁.IsIrreducible p} :=
    fun C i ↦ Fintype.ofFinite _
  have : ∀ (C : {C : Finset (Fin (m + 1)) // 0 ∈ C}) (i : Fin (e + 1)),
      Fintype {S₂ : Subring (Fin (m + 1 - C.1.card) → ℤ) //
        S₂.toAddSubgroup.index = p ^ (e - i.val)} :=
    fun C i ↦ Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [Fintype.card_sigma, Fintype.card_prod]
  simp_rw [fun (C : {C : Finset (Fin (m + 1)) // 0 ∈ C}) (i : Fin (e + 1)) ↦
    (Nat.card_eq_fintype_card (α := {S₁ : Subring (Fin C.1.card → ℤ) //
      S₁.toAddSubgroup.index = p ^ i.val ∧ S₁.IsIrreducible p})).symm,
    fun (C : {C : Finset (Fin (m + 1)) // 0 ∈ C}) (i : Fin (e + 1)) ↦
      (Nat.card_eq_fintype_card (α := {S₂ : Subring (Fin (m + 1 - C.1.card) → ℤ) //
        S₂.toAddSubgroup.index = p ^ (e - i.val)})).symm]
  simp_rw [← irredSubringCount_eq_natCard hp,
    fun (C : {C : Finset (Fin (m + 1)) // 0 ∈ C}) (i : Fin (e + 1)) ↦
      (subringCount_eq_natCard (n := m + 1 - C.1.card) (pow_pos hp.pos (e - i.val))).symm]
  rw [Finset.sum_comm, Fin.sum_univ_eq_sum_range (fun i ↦
    ∑ x : {C : Finset (Fin (m + 1)) // 0 ∈ C},
      irredSubringCount p x.1.card i * subringCount (m + 1 - x.1.card) (p ^ (e - i)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : ∑ C : {C : Finset (Fin (m + 1)) // 0 ∈ C},
        irredSubringCount p C.1.card i * subringCount (m + 1 - C.1.card) (p ^ (e - i)) =
      ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin (m + 1)) ↦ 0 ∈ C),
        irredSubringCount p C.card i * subringCount (m + 1 - C.card) (p ^ (e - i)) :=
    (Finset.sum_subtype (Finset.univ.filter (fun C : Finset (Fin (m + 1)) ↦ 0 ∈ C))
      (fun C ↦ by simp) (fun C ↦ irredSubringCount p C.card i *
        subringCount (m + 1 - C.card) (p ^ (e - i)))).symm
  rw [hsub, ← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 (m + 1))
    (g := Finset.card) (fun C hC ↦ Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr
      ⟨0, (Finset.mem_filter.mp hC).2⟩, (Finset.card_le_univ C).trans_eq (Fintype.card_fin _)⟩)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hcongr : ∑ C ∈ (Finset.univ.filter (fun C : Finset (Fin (m + 1)) ↦ 0 ∈ C)).filter
        (fun C ↦ C.card = j),
        irredSubringCount p C.card i * subringCount (m + 1 - C.card) (p ^ (e - i)) =
      ∑ _C ∈ (Finset.univ.filter (fun C : Finset (Fin (m + 1)) ↦ 0 ∈ C)).filter
        (fun C ↦ C.card = j),
        irredSubringCount p j i * subringCount (m + 1 - j) (p ^ (e - i)) :=
    Finset.sum_congr rfl fun C hC ↦ by rw [(Finset.mem_filter.mp hC).2]
  rw [hcongr, Finset.sum_const, smul_eq_mul,
    card_headCoordSubsets m j (Finset.mem_Icc.mp hj).1]
  ring

end Recurrence

section LowExponent

private lemma sum_Icc_eq_single_two {b : ℕ} (hb : 2 ≤ b) (f : ℕ → ℕ)
    (hf : ∀ j ∈ Finset.Icc 1 b, j ≠ 2 → f j = 0) :
    ∑ j ∈ Finset.Icc 1 b, f j = f 2 := by
  rw [← Finset.sum_subset (Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨by omega, hb⟩))
    fun j hj hne ↦ hf j hj (Finset.notMem_singleton.mp hne), Finset.sum_singleton]

private lemma sum_Icc_eq_two_three {b : ℕ} (hb : 3 ≤ b) (f : ℕ → ℕ)
    (hf : ∀ j ∈ Finset.Icc 1 b, j ≠ 2 → j ≠ 3 → f j = 0) :
    ∑ j ∈ Finset.Icc 1 b, f j = f 2 + f 3 := by
  have hsub : ({2, 3} : Finset ℕ) ⊆ Finset.Icc 1 b := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_subset hsub fun j hj hne ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
      exact hf j hj hne.1 hne.2,
    Finset.sum_pair (by decide)]

/-- Closed-form prime-index subring count: for any prime `p` and `n : ℕ`,
`subringCount n p = Nat.choose n 2`. -/
theorem subringCount_prime_eq_choose {p : ℕ} (hp : p.Prime) (n : ℕ) :
    subringCount n p = Nat.choose n 2 := by
  induction n with
  | zero =>
    rw [subringCount_zero_dim hp.one_lt]
    rfl
  | succ n ih =>
    cases n with
    | zero =>
      rw [subringCount_one_dim hp.one_lt]
      rfl
    | succ m =>
      have hrec := subringCount_prime_pow_rec hp (by omega : 1 ≤ m + 2) 1
      rw [pow_one, Finset.sum_range_succ, Finset.sum_range_one,
        show m + 2 - 1 = m + 1 by omega] at hrec
      have h0 : ∑ j ∈ Finset.Icc 1 (m + 2),
          Nat.choose (m + 1) (j - 1) * subringCount (m + 2 - j) (p ^ (1 - 0)) *
            irredSubringCount p j 0 = subringCount (m + 1) p := by
        rw [Finset.sum_eq_single 1]
        · simp [irredSubringCount_zero_exp hp 1]
        · intro j hj hne
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          rw [irredSubringCount_zero_exp hp j, ite_eq_right (by omega), mul_zero]
        · intro h1
          exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h1
      have h1 : ∑ j ∈ Finset.Icc 1 (m + 2),
          Nat.choose (m + 1) (j - 1) * subringCount (m + 2 - j) (p ^ (1 - 1)) *
            irredSubringCount p j 1 = m + 1 := by
        rw [sum_Icc_eq_single_two (by omega)]
        · simp [irredSubringCount_two_dim hp le_rfl]
        · intro j hj hne
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          rcases lt_or_gt_of_ne hne with hjlt | hjgt
          · have hj_eq : j = 1 := by omega
            subst hj_eq
            rw [irredSubringCount_one_dim p 1, pow_one, ite_eq_right hp.ne_one, mul_zero]
          · rw [irredSubringCount_lt_pred_eq_zero hp (by omega), mul_zero]
      rw [hrec, h0, h1, ih, Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right, add_comm]

/-- Closed-form prime-square-index subring count: for any prime `p` and `n : ℕ`,
`subringCount n (p ^ 2) = Nat.choose n 2 + Nat.choose n 3 + 3 * Nat.choose n 4`. -/
theorem subringCount_prime_sq_eq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    subringCount n (p ^ 2) = Nat.choose n 2 + Nat.choose n 3 + 3 * Nat.choose n 4 := by
  have hp2 : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
  induction n with
  | zero =>
    rw [subringCount_zero_dim hp2]
    rfl
  | succ n ih =>
    cases n with
    | zero =>
      rw [subringCount_one_dim hp2]
      rfl
    | succ m =>
      cases m with
      | zero =>
        rw [subringCount_two (pow_pos hp.pos 2)]
        rfl
      | succ k =>
        have hrec := subringCount_prime_pow_rec hp (by omega : 1 ≤ k + 3) 2
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
          show k + 3 - 1 = k + 2 by omega] at hrec
        have h0 : ∑ j ∈ Finset.Icc 1 (k + 3),
            Nat.choose (k + 2) (j - 1) * subringCount (k + 3 - j) (p ^ (2 - 0)) *
              irredSubringCount p j 0 = subringCount (k + 2) (p ^ 2) := by
          rw [Finset.sum_eq_single 1]
          · simp [irredSubringCount_zero_exp hp 1]
          · intro j hj hne
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            rw [irredSubringCount_zero_exp hp j, ite_eq_right (by omega), mul_zero]
          · intro h1
            exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h1
        have h1 : ∑ j ∈ Finset.Icc 1 (k + 3),
            Nat.choose (k + 2) (j - 1) * subringCount (k + 3 - j) (p ^ (2 - 1)) *
              irredSubringCount p j 1 = 3 * (k + 2).choose 3 := by
          rw [sum_Icc_eq_single_two (by omega)]
          · rw [show k + 3 - 2 = k + 1 by omega, show 2 - 1 = 1 by decide, pow_one,
              Nat.choose_one_right, subringCount_prime_eq_choose hp (k + 1),
              irredSubringCount_two_dim hp le_rfl, mul_one,
              show k + 2 = (k + 1) + 1 by omega, Nat.add_one_mul_choose_eq (k + 1) 2, mul_comm]
          · intro j hj hne
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            rcases lt_or_gt_of_ne hne with hjlt | hjgt
            · have hj_eq : j = 1 := by omega
              subst hj_eq
              rw [irredSubringCount_one_dim p 1, pow_one, ite_eq_right hp.ne_one, mul_zero]
            · rw [irredSubringCount_lt_pred_eq_zero hp (by omega), mul_zero]
        have h2 : ∑ j ∈ Finset.Icc 1 (k + 3),
            Nat.choose (k + 2) (j - 1) * subringCount (k + 3 - j) (p ^ (2 - 2)) *
              irredSubringCount p j 2 = (k + 2) + (k + 2).choose 2 := by
          rw [sum_Icc_eq_two_three (by omega)]
          · rw [show 2 - 2 = 0 by decide, pow_zero, subringCount_one, subringCount_one,
              irredSubringCount_two_dim hp (e := 2) (by decide), irredSubringCount_three_two hp]
            simp
          · intro j hj hne2 hne3
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            rcases lt_or_gt_of_ne hne2 with hjlt | hjgt
            · have hj_eq : j = 1 := by omega
              subst hj_eq
              rw [irredSubringCount_one_dim p 2, ite_eq_right hp2.ne', mul_zero]
            · rw [irredSubringCount_lt_pred_eq_zero hp (by omega), mul_zero]
        rw [hrec, h0, h1, h2, ih]
        have hc2 : (k + 3).choose 2 = (k + 2).choose 2 + (k + 2) := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
        have hc3 : (k + 3).choose 3 = (k + 2).choose 3 + (k + 2).choose 2 := by
          rw [Nat.choose_succ_succ, add_comm]
        have hc4 : (k + 3).choose 4 = (k + 2).choose 4 + (k + 2).choose 3 := by
          rw [Nat.choose_succ_succ, add_comm]
        rw [hc2, hc3, hc4]
        ring

/-- Concrete evaluation example deriving `f_3(2) = 3`, `f_3(4) = 4`, and `f_4(4) = 13` from
`NumberTheory.subringCount_prime_eq_choose` and `NumberTheory.subringCount_prime_sq_eq`. -/
theorem subringCount_low_exp_example :
    subringCount 3 2 = 3 ∧ subringCount 3 4 = 4 ∧ subringCount 4 4 = 13 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [subringCount_prime_eq_choose Nat.prime_two 3]
    decide
  · rw [show subringCount 3 4 = subringCount 3 (2 ^ 2) from rfl,
      subringCount_prime_sq_eq Nat.prime_two 3]
    decide
  · rw [show subringCount 4 4 = subringCount 4 (2 ^ 2) from rfl,
      subringCount_prime_sq_eq Nat.prime_two 4]
    decide

end LowExponent

end NumberTheory
