module

public import PaperLib.Combinatorics.Design.TwofoldTripleFrame
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Concrete Small 3-Frames, Transversal Designs TD(5, m), and Weight-3 Inflation

Explicit constructions of simple $3$-frames of index $\lambda = 2$ and types $3^4$ and $3^5$,
existence of transversal designs $\mathrm{TD}(5, m)$ from `ZMod m`, `GaloisField p k`, and direct
products, and Wilson's fundamental weight-$3$ inflation applied to a truncated $\mathrm{TD}(5, m)$
to yield recursive steps for $\mathrm{HRTS}(3k; 3)$ and $\mathrm{RTS}(3n, 2)$.

## Main declarations

- `PaperLib.BlockDesign.existsSimpleThreeFrame_three_four`,
  `PaperLib.BlockDesign.existsSimpleThreeFrame_three_five`: explicit simple $3$-frames of types
  $3^4$ and $3^5$.
- `PaperLib.BlockDesign.HasTD5`, `PaperLib.BlockDesign.hasTD5_of_coprime_six`,
  `PaperLib.BlockDesign.hasTD5_prime_pow`, `PaperLib.BlockDesign.HasTD5.mul`: existence of
  transversal designs $\mathrm{TD}(5, m)$ for $\gcd(m, 6) = 1$, prime powers $p^k \ge 4$, and
  products.
- `PaperLib.BlockDesign.existsSimpleThreeFrame_of_hasTD5`: truncated $\mathrm{TD}(5, m)$
  weight-$3$ inflation producing a simple $3$-frame of type $(3m)^4 (3s)^1$ for all $s \le m$.
- `PaperLib.BlockDesign.existsHRTS3_three_mul_four_mul_add`,
  `PaperLib.BlockDesign.existsRTS2_three_mul_four_mul_add_succ`: recursive steps producing
  $\mathrm{HRTS}(3(4m + s); 3)$ and $\mathrm{RTS}(3(4m + s + 1), 2)$ whenever $s \le m$.

## References

- R. Rees and D. R. Stinson, "On resolvable group-divisible designs with block size $3$,"
  *Ars Combin.* **23** (1987), 107--120.
- H. Shen, "Resolvable twofold triple systems without repeated blocks," *Kexue Tongbao* **32**
  (1987), 1441--1442.
- C. J. Colbourn and A. Rosa, *Triple Systems*, Oxford Mathematical Monographs, Oxford University
  Press, Oxford, 1999, DOI: `10.1093/oso/9780198535768.001.0001`.
-/

open Finset

public section

namespace PaperLib.BlockDesign

/-! ### Section 1: Concrete Simple 3-Frames of Types $3^4$ and $3^5$ -/

section SmallFrames

/-- Auxiliary `Fin 4 → ZMod 3` linear block of $\mathrm{TD}(4, 3)$. -/
private def td43Block (x y : ZMod 3) : Fin 4 → ZMod 3 :=
  ![x, y, x + y, x + 2 * y]

private lemma td43_exists_unique :
    ∀ i j : Fin 4, i ≠ j → ∀ u v : ZMod 3,
      ∃ p : ZMod 3 × ZMod 3,
        (td43Block p.1 p.2 i = u ∧ td43Block p.1 p.2 j = v) ∧
        ∀ q : ZMod 3 × ZMod 3, td43Block q.1 q.2 i = u ∧ td43Block q.1 q.2 j = v → q = p := by
  decide

private lemma td43_unique (i j : Fin 4) (hij : i ≠ j) (u v : ZMod 3) :
    ∃! p : ZMod 3 × ZMod 3, td43Block p.1 p.2 i = u ∧ td43Block p.1 p.2 j = v :=
  td43_exists_unique i j hij u v

/-- Explicit simple $3$-frame of type $3^4$: delete each point of every $4$-block of
$\mathrm{TD}(4, 3)$ on `Fin 4 × ZMod 3`. -/
theorem existsSimpleThreeFrame_three_four :
    ExistsSimpleThreeFrame (fun _ : Fin 4 ↦ 3) := by
  let e : ∀ _ : Fin 4, ZMod 3 ≃ Fin 3 := fun _ ↦ (ZMod.finEquiv 3).toEquiv
  let tripleOf (x y : ZMod 3) (i : Fin 4) : Finset (Σ _ : Fin 4, ZMod 3) :=
    (Finset.univ.erase i).image fun j ↦ ⟨j, td43Block x y j⟩
  let hc : (i : Fin 4) → ZMod 3 → Finset (Finset (Σ _ : Fin 4, ZMod 3)) := fun i a ↦
    ((Finset.univ : Finset (ZMod 3 × ZMod 3)).filter fun p ↦ td43Block p.1 p.2 i = a).image
      fun p ↦ tripleOf p.1 p.2 i
  have htriple_card : ∀ x y i, #(tripleOf x y i) = 3 := by
    intro x y i
    rw [card_image_of_injective _ (fun j₁ j₂ h ↦ congrArg Sigma.fst h),
      card_erase_of_mem (mem_univ i)]
    simp
  have htriple_inj : ∀ {x₁ y₁ x₂ y₂ : ZMod 3} {i₁ i₂ : Fin 4},
      tripleOf x₁ y₁ i₁ = tripleOf x₂ y₂ i₂ → i₁ = i₂ ∧ x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ y₁ x₂ y₂ i₁ i₂ hEq
    have h1 : Finset.univ.erase i₁ = Finset.univ.erase i₂ := by
      have himg := congrArg (Finset.image Sigma.fst) hEq
      simpa [tripleOf, Finset.image_image, Function.comp_def] using himg
    have hi : i₁ = i₂ := by
      by_contra hne
      have hmem : i₁ ∈ Finset.univ.erase i₂ := mem_erase.mpr ⟨hne, mem_univ _⟩
      rw [← h1] at hmem
      exact (mem_erase.mp hmem).1 rfl
    subst hi
    have hcardErase : 1 < #(Finset.univ.erase i₁) := by
      rw [card_erase_of_mem (mem_univ i₁)]; simp
    obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := one_lt_card.mp hcardErase
    have hval : ∀ j ∈ Finset.univ.erase i₁, td43Block x₁ y₁ j = td43Block x₂ y₂ j := by
      intro j hj
      have hmem : (⟨j, td43Block x₁ y₁ j⟩ : Σ _ : Fin 4, ZMod 3) ∈ tripleOf x₂ y₂ i₁ :=
        hEq ▸ mem_image_of_mem _ hj
      rcases mem_image.mp hmem with ⟨j', _, hsig⟩
      have hjj : j' = j := congrArg Sigma.fst hsig
      subst hjj
      exact (eq_of_heq (Sigma.mk.inj hsig).2).symm
    obtain ⟨p, _, huniq⟩ := td43_unique j₁ j₂ hjne (td43Block x₁ y₁ j₁) (td43Block x₁ y₁ j₂)
    have hp1 : (x₁, y₁) = p := huniq (x₁, y₁) ⟨rfl, rfl⟩
    have hp2 : (x₂, y₂) = p := huniq (x₂, y₂) ⟨(hval j₁ hj₁).symm, (hval j₂ hj₂).symm⟩
    have hp12 : (x₁, y₁) = (x₂, y₂) := hp1.trans hp2.symm
    exact ⟨rfl, congrArg Prod.fst hp12, congrArg Prod.snd hp12⟩
  refine existsSimpleThreeFrame_of_fiberEquiv e hc ?_ ?_ ?_
  · intro i a
    refine ⟨isPartitionOf_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · intro B hB
      rcases mem_image.mp hB with ⟨p, _, rfl⟩
      refine ⟨card_pos.mp (by rw [htriple_card]; omega), fun q hq ↦ ?_⟩
      rcases mem_image.mp hq with ⟨j, hj, rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, (mem_erase.mp hj).1⟩
    · intro B₁ hB₁ B₂ hB₂ hne
      rcases mem_image.mp (mem_coe.mp hB₁) with ⟨p₁, hp₁, rfl⟩
      rcases mem_image.mp (mem_coe.mp hB₂) with ⟨p₂, hp₂, rfl⟩
      rw [Function.onFun, id_eq, disjoint_left]
      intro q hq₁ hq₂
      rcases mem_image.mp hq₁ with ⟨j₁, hj₁, rfl⟩
      rcases mem_image.mp hq₂ with ⟨j₂, hj₂, hsig⟩
      have hjj : j₂ = j₁ := congrArg Sigma.fst hsig
      subst hjj
      have hv : td43Block p₂.1 p₂.2 j₂ = td43Block p₁.1 p₁.2 j₂ :=
        eq_of_heq (Sigma.mk.inj hsig).2
      have hij : i ≠ j₂ := (mem_erase.mp hj₁).1.symm
      obtain ⟨r, _, huniq⟩ := td43_unique i j₂ hij a (td43Block p₁.1 p₁.2 j₂)
      have hr1 := huniq p₁ ⟨(mem_filter.mp hp₁).2, rfl⟩
      have hr2 := huniq p₂ ⟨(mem_filter.mp hp₂).2, hv⟩
      exact hne (congrArg (fun p : ZMod 3 × ZMod 3 ↦ tripleOf p.1 p.2 i) (hr1.trans hr2.symm))
    · intro q hq
      have hqi : q.1 ≠ i := (mem_filter.mp hq).2
      obtain ⟨p, ⟨hpi, hpq⟩, _⟩ := td43_unique i q.1 hqi.symm a q.2
      exact ⟨tripleOf p.1 p.2 i,
        mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hpi⟩),
        mem_image.mpr ⟨q.1, mem_erase.mpr ⟨hqi, mem_univ _⟩, Sigma.ext rfl (by simp [hpq])⟩⟩
    · intro B hB
      rcases mem_image.mp hB with ⟨p, _, rfl⟩
      exact htriple_card p.1 p.2 i
  · intro p₁ p₂ hne
    rw [disjoint_left]
    intro B hB₁ hB₂
    rcases mem_image.mp hB₁ with ⟨r₁, hr₁, rfl⟩
    rcases mem_image.mp hB₂ with ⟨r₂, hr₂, hEq⟩
    obtain ⟨hi, hx, hy⟩ := htriple_inj hEq.symm
    rcases p₁ with ⟨i₁, a₁⟩; rcases p₂ with ⟨i₂, a₂⟩
    simp only at hi
    subst hi
    have h1 : td43Block r₁.1 r₁.2 i₁ = a₁ := (mem_filter.mp hr₁).2
    have h2 : td43Block r₂.1 r₂.2 i₁ = a₂ := (mem_filter.mp hr₂).2
    rw [hx, hy] at h1
    exact hne (Sigma.ext rfl (heq_of_eq (h1.symm.trans h2)))
  · intro p q hpq
    split_ifs with hfst
    · refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun B hB ↦ ?_)
      rcases mem_filter.mp hB with ⟨hBbi, hpB, hqB⟩
      rcases mem_biUnion.mp hBbi with ⟨r, _, hBr⟩
      rcases mem_image.mp hBr with ⟨u, _, rfl⟩
      rcases mem_image.mp hpB with ⟨j₁, _, hjp⟩
      rcases mem_image.mp hqB with ⟨j₂, _, hjq⟩
      have hj1 : j₁ = p.1 := congrArg Sigma.fst hjp
      have hj2 : j₂ = q.1 := congrArg Sigma.fst hjq
      have h12 : j₁ = j₂ := hj1.trans (hfst.trans hj2.symm)
      subst h12
      exact hpq (hjp.symm.trans hjq)
    · obtain ⟨u, ⟨hup, huq⟩, huniq⟩ := td43_unique p.1 q.1 hfst p.2 q.2
      have hset : (((Finset.univ : Finset (Σ _ : Fin 4, ZMod 3)).biUnion
            fun r ↦ hc r.1 r.2).filter fun B ↦ p ∈ B ∧ q ∈ B) =
          ((Finset.univ.erase p.1).erase q.1).image fun i ↦ tripleOf u.1 u.2 i := by
        ext B
        simp only [mem_filter, mem_biUnion, mem_univ, true_and, mem_image, mem_erase]
        constructor
        · rintro ⟨⟨r, hBr⟩, hpB, hqB⟩
          rcases mem_image.mp hBr with ⟨v, _, rfl⟩
          rcases mem_image.mp hpB with ⟨j₁, hj₁, hjp⟩
          rcases mem_image.mp hqB with ⟨j₂, hj₂, hjq⟩
          have hj1 : j₁ = p.1 := congrArg Sigma.fst hjp
          have hj2 : j₂ = q.1 := congrArg Sigma.fst hjq
          have hv1 : td43Block v.1 v.2 p.1 = p.2 := by
            subst hj1; exact eq_of_heq (Sigma.mk.inj hjp).2
          have hv2 : td43Block v.1 v.2 q.1 = q.2 := by
            subst hj2; exact eq_of_heq (Sigma.mk.inj hjq).2
          have hvu : v = u := huniq v ⟨hv1, hv2⟩
          subst hvu
          refine ⟨r.1, ⟨fun h ↦ (mem_erase.mp hj₂).1 (hj2.trans h.symm),
            fun h ↦ (mem_erase.mp hj₁).1 (hj1.trans h.symm), trivial⟩, rfl⟩
        · rintro ⟨i, ⟨hiq, hip, _⟩, rfl⟩
          refine ⟨⟨⟨i, td43Block u.1 u.2 i⟩,
            mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, rfl⟩)⟩,
            mem_image.mpr ⟨p.1, mem_erase.mpr ⟨hip.symm, mem_univ _⟩,
              Sigma.ext rfl (heq_of_eq hup)⟩,
            mem_image.mpr ⟨q.1, mem_erase.mpr ⟨hiq.symm, mem_univ _⟩,
              Sigma.ext rfl (heq_of_eq huq)⟩⟩
      rw [hset, card_image_of_injective _ (fun i₁ i₂ h ↦ (htriple_inj h).1),
        card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hfst, mem_univ _⟩),
        card_erase_of_mem (mem_univ _)]
      simp

/-- The $4$ base triples on `ZMod 5 × ZMod 3` avoiding group `0`, generating a simple $3$-frame
of type $3^5$ under `(ZMod 5 × ZMod 3)`-translation. -/
private def frame35Triple : Fin 4 → Finset (ZMod 5 × ZMod 3) :=
  ![{(1, 0), (2, 0), (3, 1)},
    {(1, 1), (2, 2), (4, 2)},
    {(1, 2), (3, 2), (4, 1)},
    {(2, 1), (3, 0), (4, 0)}]

private lemma frame35Triple_card : ∀ k : Fin 4, #(frame35Triple k) = 3 := by decide

private lemma frame35Triple_avoid : ∀ k : Fin 4, ∀ p ∈ frame35Triple k, p.1 ≠ 0 := by decide

private lemma frame35Triple_disj :
    ∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → ∀ p : ZMod 5 × ZMod 3,
      p ∈ frame35Triple k₁ → p ∉ frame35Triple k₂ := by decide

private lemma frame35Triple_cover :
    ∀ p : ZMod 5 × ZMod 3, p.1 ≠ 0 → ∃ k : Fin 4, p ∈ frame35Triple k := by decide

private lemma frame35Triple_shift_ne :
    ∀ (g : ZMod 5 × ZMod 3) (k₁ k₂ : Fin 4), (g ≠ (0, 0) ∨ k₁ ≠ k₂) →
      ∃ p : ZMod 5 × ZMod 3,
        (p ∈ frame35Triple k₁ ∧ (p.1 - g.1, p.2 - g.2) ∉ frame35Triple k₂) ∨
        (p ∉ frame35Triple k₁ ∧ (p.1 - g.1, p.2 - g.2) ∈ frame35Triple k₂) := by decide

private lemma frame35Triple_pair_count :
    ∀ d : ZMod 5 × ZMod 3, d ≠ (0, 0) →
      #((Finset.univ : Finset ((ZMod 5 × ZMod 3) × Fin 4)).filter fun gk ↦
          (-gk.1.1, -gk.1.2) ∈ frame35Triple gk.2 ∧
          (d.1 - gk.1.1, d.2 - gk.1.2) ∈ frame35Triple gk.2) =
        if d.1 = 0 then 0 else 2 := by decide

/-- Explicit simple $3$-frame of type $3^5$ via `(ZMod 5 × ZMod 3)`-cyclic translates of
`frame35Triple`. -/
theorem existsSimpleThreeFrame_three_five :
    ExistsSimpleThreeFrame (fun _ : ZMod 5 ↦ 3) := by
  let e : ∀ _ : ZMod 5, ZMod 3 ≃ Fin 3 := fun _ ↦ (ZMod.finEquiv 3).toEquiv
  let shiftEmb (g : ZMod 5 × ZMod 3) : (ZMod 5 × ZMod 3) ↪ (Σ _ : ZMod 5, ZMod 3) :=
    ⟨fun p ↦ ⟨p.1 + g.1, p.2 + g.2⟩, fun p₁ p₂ h ↦ by
      have h1 : p₁.1 + g.1 = p₂.1 + g.1 := congrArg Sigma.fst h
      have h2 : p₁.2 + g.2 = p₂.2 + g.2 := eq_of_heq (Sigma.mk.inj h).2
      exact Prod.ext (add_right_cancel h1) (add_right_cancel h2)⟩
  let block35 (g : ZMod 5 × ZMod 3) (k : Fin 4) : Finset (Σ _ : ZMod 5, ZMod 3) :=
    (frame35Triple k).map (shiftEmb g)
  have hmem_block35 : ∀ g k (p : Σ _ : ZMod 5, ZMod 3),
      p ∈ block35 g k ↔ (p.1 - g.1, p.2 - g.2) ∈ frame35Triple k := by
    intro g k p
    simp only [block35, mem_map, shiftEmb]
    constructor
    · rintro ⟨q, hq, hEq⟩
      have h1 : q.1 + g.1 = p.1 := congrArg Sigma.fst hEq
      have h2 : q.2 + g.2 = p.2 := eq_of_heq (Sigma.mk.inj hEq).2
      have hq' : (p.1 - g.1, p.2 - g.2) = q :=
        Prod.ext (eq_sub_of_add_eq h1).symm (eq_sub_of_add_eq h2).symm
      rwa [hq']
    · intro hp
      exact ⟨(p.1 - g.1, p.2 - g.2), hp,
        Sigma.ext (sub_add_cancel _ _) (heq_of_eq (sub_add_cancel _ _))⟩
  have hblock35_inj : Function.Injective fun gk : (ZMod 5 × ZMod 3) × Fin 4 ↦
      block35 gk.1 gk.2 := by
    rintro ⟨g₁, k₁⟩ ⟨g₂, k₂⟩ hEq
    by_contra hne
    let d : ZMod 5 × ZMod 3 := (g₂.1 - g₁.1, g₂.2 - g₁.2)
    have hd : d ≠ (0, 0) ∨ k₁ ≠ k₂ := by
      by_cases hk : k₁ = k₂
      · left
        intro hd0
        have h1 : g₂.1 = g₁.1 := sub_eq_zero.mp (congrArg Prod.fst hd0)
        have h2 : g₂.2 = g₁.2 := sub_eq_zero.mp (congrArg Prod.snd hd0)
        exact hne (Prod.ext (Prod.ext h1.symm h2.symm) hk)
      · exact Or.inr hk
    obtain ⟨p, hp⟩ := frame35Triple_shift_ne d k₁ k₂ hd
    dsimp only at hEq
    have hmemEq : (⟨p.1 + g₁.1, p.2 + g₁.2⟩ : Σ _ : ZMod 5, ZMod 3) ∈ block35 g₁ k₁ ↔
        (⟨p.1 + g₁.1, p.2 + g₁.2⟩ : Σ _ : ZMod 5, ZMod 3) ∈ block35 g₂ k₂ := by rw [hEq]
    rw [hmem_block35, hmem_block35] at hmemEq
    have h1 : (p.1 + g₁.1 - g₁.1, p.2 + g₁.2 - g₁.2) = p :=
      Prod.ext (add_sub_cancel_right _ _) (add_sub_cancel_right _ _)
    have h2 : (p.1 + g₁.1 - g₂.1, p.2 + g₁.2 - g₂.2) = (p.1 - d.1, p.2 - d.2) :=
      Prod.ext (by dsimp [d]; ring) (by dsimp [d]; ring)
    rw [h1, h2] at hmemEq
    rcases hp with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · exact hR (hmemEq.mp hL)
    · exact hL (hmemEq.mpr hR)
  let hc : (i : ZMod 5) → ZMod 3 → Finset (Finset (Σ _ : ZMod 5, ZMod 3)) := fun i a ↦
    (Finset.univ : Finset (Fin 4)).image (block35 (i, a))
  refine existsSimpleThreeFrame_of_fiberEquiv e hc ?_ ?_ ?_
  · intro i a
    refine ⟨isPartitionOf_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · intro B hB
      rcases mem_image.mp hB with ⟨k, _, rfl⟩
      refine ⟨card_pos.mp (by rw [card_map, frame35Triple_card k]; omega), fun p hp ↦ ?_⟩
      have hmem := (hmem_block35 (i, a) k p).mp hp
      exact mem_filter.mpr ⟨mem_univ _,
        fun hpi ↦ frame35Triple_avoid k _ hmem (by simp [hpi])⟩
    · intro B₁ hB₁ B₂ hB₂ hne
      rcases mem_image.mp (mem_coe.mp hB₁) with ⟨k₁, _, rfl⟩
      rcases mem_image.mp (mem_coe.mp hB₂) with ⟨k₂, _, rfl⟩
      have hk : k₁ ≠ k₂ := fun h ↦ hne (congrArg (block35 (i, a)) h)
      rw [Function.onFun, id_eq, disjoint_left]
      intro p hp₁ hp₂
      exact frame35Triple_disj k₁ k₂ hk _ ((hmem_block35 _ _ _).mp hp₁)
        ((hmem_block35 _ _ _).mp hp₂)
    · intro p hp
      have hne0 : (p.1 - i, p.2 - a).1 ≠ 0 := sub_ne_zero.mpr (mem_filter.mp hp).2
      obtain ⟨k, hk⟩ := frame35Triple_cover (p.1 - i, p.2 - a) hne0
      exact ⟨block35 (i, a) k, mem_image_of_mem _ (mem_univ k), (hmem_block35 _ _ _).mpr hk⟩
    · intro B hB
      rcases mem_image.mp hB with ⟨k, _, rfl⟩
      rw [card_map]
      exact frame35Triple_card k
  · intro p₁ p₂ hne
    rw [disjoint_left]
    intro B hB₁ hB₂
    rcases mem_image.mp hB₁ with ⟨k₁, _, rfl⟩
    rcases mem_image.mp hB₂ with ⟨k₂, _, hEq⟩
    have hgk := hblock35_inj (a₁ := ((p₁.1, p₁.2), k₁)) (a₂ := ((p₂.1, p₂.2), k₂)) hEq.symm
    have hg := congrArg Prod.fst hgk
    exact hne (Sigma.ext (congrArg Prod.fst hg) (heq_of_eq (congrArg Prod.snd hg)))
  · intro p q hpq
    let d : ZMod 5 × ZMod 3 := (q.1 - p.1, q.2 - p.2)
    have hd : d ≠ (0, 0) := by
      intro hd0
      have h1 : q.1 = p.1 := sub_eq_zero.mp (congrArg Prod.fst hd0)
      have h2 : q.2 = p.2 := sub_eq_zero.mp (congrArg Prod.snd hd0)
      exact hpq (Sigma.ext h1.symm (heq_of_eq h2.symm))
    let blocksS : Finset (Finset (Σ _ : ZMod 5, ZMod 3)) :=
      (Finset.univ : Finset (Σ _ : ZMod 5, ZMod 3)).biUnion fun r ↦ hc r.1 r.2
    have hcard_eq : #(blocksS.filter fun B ↦ p ∈ B ∧ q ∈ B) =
        #((Finset.univ : Finset ((ZMod 5 × ZMod 3) × Fin 4)).filter fun gk ↦
            (-gk.1.1, -gk.1.2) ∈ frame35Triple gk.2 ∧
            (d.1 - gk.1.1, d.2 - gk.1.2) ∈ frame35Triple gk.2) := by
      refine (Finset.card_bij
        (fun gk _ ↦ block35 (gk.1.1 + p.1, gk.1.2 + p.2) gk.2) ?_ ?_ ?_).symm
      · intro gk hgk
        rcases mem_filter.mp hgk with ⟨_, h0, hd'⟩
        refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨⟨gk.1.1 + p.1, gk.1.2 + p.2⟩, mem_univ _,
          mem_image_of_mem _ (mem_univ gk.2)⟩, ?_, ?_⟩
        · rw [hmem_block35]
          have h1 : (p.1 - (gk.1.1 + p.1), p.2 - (gk.1.2 + p.2)) = (-gk.1.1, -gk.1.2) :=
            Prod.ext (by ring) (by ring)
          rwa [h1]
        · rw [hmem_block35]
          have h2 : (q.1 - (gk.1.1 + p.1), q.2 - (gk.1.2 + p.2)) =
              (d.1 - gk.1.1, d.2 - gk.1.2) :=
            Prod.ext (by dsimp [d]; ring) (by dsimp [d]; ring)
          rwa [h2]
      · intro gk₁ _ gk₂ _ hEq
        have h := hblock35_inj
          (a₁ := ((gk₁.1.1 + p.1, gk₁.1.2 + p.2), gk₁.2))
          (a₂ := ((gk₂.1.1 + p.1, gk₂.1.2 + p.2), gk₂.2)) hEq
        have h1 : gk₁.1.1 = gk₂.1.1 := add_right_cancel (congrArg (fun x ↦ x.1.1) h)
        have h2 : gk₁.1.2 = gk₂.1.2 := add_right_cancel (congrArg (fun x ↦ x.1.2) h)
        exact Prod.ext (Prod.ext h1 h2) (congrArg (fun x ↦ x.2) h)
      · intro B hB
        rcases mem_filter.mp hB with ⟨hBbi, hpB, hqB⟩
        rcases mem_biUnion.mp hBbi with ⟨r, _, hBr⟩
        rcases mem_image.mp hBr with ⟨k, _, rfl⟩
        refine ⟨((r.1 - p.1, r.2 - p.2), k), mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
        · have h1 := (hmem_block35 (r.1, r.2) k p).mp hpB
          have heq : (-(r.1 - p.1), -(r.2 - p.2)) = (p.1 - r.1, p.2 - r.2) :=
            Prod.ext (by ring) (by ring)
          rwa [heq]
        · have h2 := (hmem_block35 (r.1, r.2) k q).mp hqB
          have heq : (d.1 - (r.1 - p.1), d.2 - (r.2 - p.2)) = (q.1 - r.1, q.2 - r.2) :=
            Prod.ext (by dsimp [d]; ring) (by dsimp [d]; ring)
          rwa [heq]
        · congr 1
          exact Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _)
    change #{B ∈ blocksS | p ∈ B ∧ q ∈ B} = _
    rw [hcard_eq, frame35Triple_pair_count d hd]
    have hfst : d.1 = 0 ↔ p.1 = q.1 := by simp [d, sub_eq_zero, eq_comm]
    simp [hfst]

end SmallFrames

/-! ### Section 2: Transversal Designs $\mathrm{TD}(5, m)$ and Weight-3 Inflation -/

section TD5Inflation

/-- Existence of a transversal design $\mathrm{TD}(5, m)$ represented as a family of functions
`Fin 5 → α` on a finite type `α` of cardinality `m` such that every pair of values on distinct
coordinates determines a unique block. -/
def HasTD5 (m : ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (blocks : Finset (Fin 5 → α)),
    Fintype.card α = m ∧
    ∀ (i j : Fin 5), i ≠ j → ∀ (x y : α),
      ∃! f : Fin 5 → α, f ∈ blocks ∧ f i = x ∧ f j = y

/-- Any finite commutative ring `R` of cardinality `m` admitting `4` elements with pairwise unit
differences yields `HasTD5 m`. -/
private lemma hasTD5_of_commRing_four_units {R : Type} [CommRing R] [Fintype R]
    {m : ℕ} (hcard : Fintype.card R = m) (c : Fin 4 → R)
    (hunit : ∀ i j : Fin 4, i ≠ j → IsUnit (c j - c i)) : HasTD5 m := by
  classical
  let line (p : R × R) : Fin 5 → R :=
    Fin.cons p.2 fun i : Fin 4 ↦ p.1 + c i * p.2
  let blocks : Finset (Fin 5 → R) := (Finset.univ : Finset (R × R)).image line
  refine ⟨R, inferInstance, inferInstance, blocks, hcard, ?_⟩
  intro i j hij x y
  revert hij
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
  · intro hij; exact absurd rfl hij
  · intro j' _
    refine ⟨line (y - c j' * x, x),
      ⟨mem_image_of_mem _ (mem_univ _), rfl, by simp [line]⟩, ?_⟩
    rintro _ ⟨hf, h0, hj⟩
    rcases mem_image.mp hf with ⟨⟨a, b⟩, _, rfl⟩
    have hb : b = x := h0
    have ha : a + c j' * b = y := by simpa [line] using hj
    have heq : (a, b) = (y - c j' * x, x) :=
      Prod.ext (by rw [hb] at ha; exact eq_sub_of_add_eq ha) hb
    rw [heq]
  · intro i' _
    refine ⟨line (x - c i' * y, y),
      ⟨mem_image_of_mem _ (mem_univ _), by simp [line], rfl⟩, ?_⟩
    rintro _ ⟨hf, hi, h0⟩
    rcases mem_image.mp hf with ⟨⟨a, b⟩, _, rfl⟩
    have hb : b = y := h0
    have ha : a + c i' * b = x := by simpa [line] using hi
    have heq : (a, b) = (x - c i' * y, y) :=
      Prod.ext (by rw [hb] at ha; exact eq_sub_of_add_eq ha) hb
    rw [heq]
  · intro j' i' hij
    have hij' : i' ≠ j' := fun h ↦ hij (congrArg Fin.succ h)
    obtain ⟨u, hu⟩ := hunit i' j' hij'
    let y₀ : R := (y - x) * (↑u⁻¹ : R)
    let x₀ : R := x - c i' * y₀
    have hy₀ : (c j' - c i') * y₀ = y - x := by
      dsimp [y₀]
      rw [← hu, ← mul_assoc, mul_comm (↑u : R) (y - x), mul_assoc, Units.mul_inv, mul_one]
    refine ⟨line (x₀, y₀),
      ⟨mem_image_of_mem _ (mem_univ _), by simp [line, x₀], ?_⟩, ?_⟩
    · simp only [line, Fin.cons_succ]
      calc x₀ + c j' * y₀ = x + (c j' - c i') * y₀ := by dsimp [x₀]; ring
        _ = x + (y - x) := by rw [hy₀]
        _ = y := by ring
    · rintro _ ⟨hf, hi, hj⟩
      rcases mem_image.mp hf with ⟨⟨a, b⟩, _, rfl⟩
      simp only [line, Fin.cons_succ] at hi hj
      have hdiff : (c j' - c i') * b = y - x := by
        calc (c j' - c i') * b = (a + c j' * b) - (a + c i' * b) := by ring
          _ = y - x := by rw [hj, hi]
      have hb : b = y₀ := by
        dsimp [y₀]
        rw [← hdiff, ← hu, mul_comm (↑u : R) b, mul_assoc, Units.mul_inv, mul_one]
      have ha : a = x₀ := by
        dsimp [x₀]
        calc a = (a + c i' * b) - c i' * b := by ring
          _ = x - c i' * y₀ := by rw [hi, hb]
      have hpair : (a, b) = (x₀, y₀) := Prod.ext ha hb
      rw [hpair]

/-- Existence of $\mathrm{TD}(5, m)$ for every positive integer $m$ coprime to $6$ via `ZMod m`. -/
theorem hasTD5_of_coprime_six {m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m 6) : HasTD5 m := by
  have : NeZero m := ⟨hm.ne'⟩
  have hu1 : IsUnit (1 : ZMod m) := isUnit_one
  have hu2 : IsUnit (2 : ZMod m) :=
    (ZMod.isUnit_iff_coprime 2 m).mpr (hcop.symm.coprime_dvd_left (by decide : 2 ∣ 6))
  have hu3 : IsUnit (3 : ZMod m) :=
    (ZMod.isUnit_iff_coprime 3 m).mpr (hcop.symm.coprime_dvd_left (by decide : 3 ∣ 6))
  refine hasTD5_of_commRing_four_units (ZMod.card m) ![0, 1, 2, 3] ?_
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  · change IsUnit ((1 : ZMod m) - 0); rw [sub_zero]; exact hu1
  · change IsUnit ((2 : ZMod m) - 0); rw [sub_zero]; exact hu2
  · change IsUnit ((3 : ZMod m) - 0); rw [sub_zero]; exact hu3
  · change IsUnit ((0 : ZMod m) - 1); rw [zero_sub]; exact hu1.neg
  · change IsUnit ((2 : ZMod m) - 1); rw [show (2 : ZMod m) - 1 = 1 by ring]; exact hu1
  · change IsUnit ((3 : ZMod m) - 1); rw [show (3 : ZMod m) - 1 = 2 by ring]; exact hu2
  · change IsUnit ((0 : ZMod m) - 2); rw [zero_sub]; exact hu2.neg
  · change IsUnit ((1 : ZMod m) - 2); rw [show (1 : ZMod m) - 2 = -1 by ring]; exact hu1.neg
  · change IsUnit ((3 : ZMod m) - 2); rw [show (3 : ZMod m) - 2 = 1 by ring]; exact hu1
  · change IsUnit ((0 : ZMod m) - 3); rw [zero_sub]; exact hu3.neg
  · change IsUnit ((1 : ZMod m) - 3); rw [show (1 : ZMod m) - 3 = -2 by ring]; exact hu2.neg
  · change IsUnit ((2 : ZMod m) - 3); rw [show (2 : ZMod m) - 3 = -1 by ring]; exact hu1.neg

/-- Existence of $\mathrm{TD}(5, p^k)$ for every prime power $p^k \ge 4$ via `GaloisField p k`. -/
theorem hasTD5_prime_pow (p k : ℕ) [Fact p.Prime] (hk : 0 < k) (h4 : 4 ≤ p ^ k) :
    HasTD5 (p ^ k) := by
  classical
  let F := GaloisField p k
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = p ^ k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne']
  let e : Fin (p ^ k) ≃ F := (Fintype.equivFinOfCardEq hcard).symm
  let c : Fin 4 → F := fun i ↦ e ⟨i.1, lt_of_lt_of_le i.2 h4⟩
  refine hasTD5_of_commRing_four_units hcard c fun i j hij ↦ ?_
  refine isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hij ?_)
  have hfin := congrArg Fin.val (e.injective h)
  exact Fin.ext hfin.symm

/-- Direct product closure for $\mathrm{TD}(5, m)$: `HasTD5 a → HasTD5 b → HasTD5 (a * b)`. -/
theorem HasTD5.mul {a b : ℕ} (ha : HasTD5 a) (hb : HasTD5 b) : HasTD5 (a * b) := by
  obtain ⟨α, _, _, blA, hcardA, hA⟩ := ha
  obtain ⟨β, _, _, blB, hcardB, hB⟩ := hb
  let prodLine : (Fin 5 → α) × (Fin 5 → β) → (Fin 5 → α × β) :=
    fun fg i ↦ (fg.1 i, fg.2 i)
  let blocks : Finset (Fin 5 → α × β) := (blA ×ˢ blB).image prodLine
  refine ⟨α × β, inferInstance, inferInstance, blocks, by simp [hcardA, hcardB], ?_⟩
  intro i j hij x y
  obtain ⟨f, ⟨hf, hfi, hfj⟩, huf⟩ := hA i j hij x.1 y.1
  obtain ⟨g, ⟨hg, hgi, hgj⟩, hug⟩ := hB i j hij x.2 y.2
  refine ⟨prodLine (f, g),
    ⟨mem_image_of_mem _ (mem_product.mpr ⟨hf, hg⟩), Prod.ext hfi hgi, Prod.ext hfj hgj⟩, ?_⟩
  rintro _ ⟨hmem, hi, hj⟩
  rcases mem_image.mp hmem with ⟨⟨f', g'⟩, hfg', rfl⟩
  rcases mem_product.mp hfg' with ⟨hf', hg'⟩
  have hfe : f' = f := huf f' ⟨hf', congrArg Prod.fst hi, congrArg Prod.fst hj⟩
  have hge : g' = g := hug g' ⟨hg', congrArg Prod.snd hi, congrArg Prod.snd hj⟩
  subst hfe; subst hge; rfl

/-- **Truncated $\mathrm{TD}(5, m)$ Weight-$3$ Frame Inflation**: from `HasTD5 m` and $s \le m$,
inflating each $4$-block by a $3^4$-frame and each $5$-block by a $3^5$-frame yields a simple
$3$-frame of type `(3m)^4 (3s)^1`. -/
theorem existsSimpleThreeFrame_of_hasTD5 {m s : ℕ} (hTD : HasTD5 m) (hs : s ≤ m) :
    ExistsSimpleThreeFrame (![3 * m, 3 * m, 3 * m, 3 * m, 3 * s] : Fin 5 → ℕ) := by
  obtain ⟨α, _, _, tdBlocks, hcard, hTD⟩ := hTD
  obtain ⟨hc4, hF4⟩ := (existsSimpleThreeFrame_iff _).mp existsSimpleThreeFrame_three_four
  obtain ⟨hc5, hF5⟩ := (existsSimpleThreeFrame_iff _).mp existsSimpleThreeFrame_three_five
  rw [isSimpleThreeFrame_iff] at hF4 hF5
  let e5 : Fin 5 ≃ ZMod 5 := (ZMod.finEquiv 5).toEquiv.symm
  let eF5 : (Σ _ : ZMod 5, Fin 3) ≃ (Σ _ : Fin 5, Fin 3) :=
    ⟨fun p ↦ ⟨e5.symm p.1, p.2⟩, fun p ↦ ⟨e5 p.1, p.2⟩,
      fun p ↦ Sigma.ext (e5.apply_symm_apply p.1) (heq_of_eq rfl),
      fun p ↦ Sigma.ext (e5.symm_apply_apply p.1) (heq_of_eq rfl)⟩
  let hc5' : (c : Fin 5) → Fin 3 → Finset (Finset (Σ _ : Fin 5, Fin 3)) := fun c z ↦
    (hc5 (e5 c) z).map (Finset.mapEmbedding eF5.toEmbedding).toEmbedding
  have hF5' : IsSimpleThreeFrame (fun _ : Fin 5 ↦ 3) hc5' := by
    rw [isSimpleThreeFrame_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro c z
      have hmap := isPartitionOf_map eF5.toEmbedding (hF5.1 (e5 c) z).1
      have hS : (Finset.univ.filter fun p : Σ _ : ZMod 5, Fin 3 ↦ p.1 ≠ e5 c).map
            eF5.toEmbedding =
          Finset.univ.filter fun p : Σ _ : Fin 5, Fin 3 ↦ p.1 ≠ c := by
        ext p
        simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨q, hq, rfl⟩ heq
          exact hq (e5.symm.injective (by simpa [eF5] using heq))
        · intro hp
          exact ⟨eF5.symm p, fun heq ↦ hp (e5.injective heq), eF5.apply_symm_apply p⟩
      rw [hS] at hmap
      refine ⟨hmap, fun B hB ↦ ?_⟩
      rcases (mem_mapBlocks eF5.toEmbedding).mp hB with ⟨A, hA, rfl⟩
      rw [card_map]
      exact (hF5.1 (e5 c) z).2 A hA
    · intro p₁ p₂ hne
      have hne' : eF5.symm p₁ ≠ eF5.symm p₂ := eF5.symm.injective.ne hne
      have hd := hF5.2.1 (eF5.symm p₁) (eF5.symm p₂) hne'
      rw [disjoint_left]
      intro B hB₁ hB₂
      rcases (mem_mapBlocks eF5.toEmbedding).mp hB₁ with ⟨A₁, hA₁, rfl⟩
      rcases (mem_mapBlocks eF5.toEmbedding).mp hB₂ with ⟨A₂, hA₂, hEq⟩
      have hAeq : A₁ = A₂ := (Finset.mapEmbedding eF5.toEmbedding).injective hEq.symm
      exact disjoint_left.mp hd hA₁ (hAeq ▸ hA₂)
    · intro p q hpq
      let bl5 := (Finset.univ : Finset (Σ _ : ZMod 5, Fin 3)).biUnion fun r ↦ hc5 r.1 r.2
      let bl5' := (Finset.univ : Finset (Σ _ : Fin 5, Fin 3)).biUnion fun r ↦ hc5' r.1 r.2
      have hEq : bl5' = bl5.map (Finset.mapEmbedding eF5.toEmbedding).toEmbedding := by
        ext B
        simp only [bl5', bl5, hc5', mem_biUnion, mem_univ, true_and, mem_mapBlocks]
        exact ⟨fun ⟨r, A, hA, hE⟩ ↦ ⟨A, ⟨⟨e5 r.1, r.2⟩, hA⟩, hE⟩,
          fun ⟨A, ⟨r, hA⟩, hE⟩ ↦ ⟨⟨e5.symm r.1, r.2⟩, A, by simpa using hA, hE⟩⟩
      change #{B ∈ bl5' | p ∈ B ∧ q ∈ B} = _
      rw [hEq, card_filter_mapBlocks]
      have hfilt : (bl5.filter fun A ↦ p ∈ A.map eF5.toEmbedding ∧ q ∈ A.map eF5.toEmbedding) =
          bl5.filter fun A ↦ eF5.symm p ∈ A ∧ eF5.symm q ∈ A := by
        ext A; simp
      rw [hfilt]
      have hfst : (eF5.symm p).1 = (eF5.symm q).1 ↔ p.1 = q.1 := e5.injective.eq_iff
      simpa [hfst] using hF5.2.2 (eF5.symm p) (eF5.symm q) (eF5.symm.injective.ne hpq)
  rw [isSimpleThreeFrame_iff] at hF5'
  let eα : α ≃ Fin m := Fintype.equivFinOfCardEq hcard
  let inS (x : α) : Prop := (eα x).1 < s
  let β : Fin 5 → Type := fun c ↦ {x : α // c.1 < 4 ∨ inS x} × Fin 3
  have hcardLt : ∀ c : Fin 5, c.1 < 4 → Fintype.card (β c) = 3 * m := by
    intro c hc
    let eC : {x : α // c.1 < 4 ∨ inS x} ≃ α :=
      ⟨fun x ↦ x.1, fun x ↦ ⟨x, Or.inl hc⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    simp only [β, Fintype.card_prod, Fintype.card_fin, Fintype.card_congr eC, hcard, mul_comm]
  have hcard4 : Fintype.card (β 4) = 3 * s := by
    let eS : {x : α // (4 : Fin 5).1 < 4 ∨ inS x} ≃ Fin s :=
      ⟨fun x ↦ ⟨(eα x.1).1, x.2.resolve_left (by decide)⟩,
       fun u ↦ ⟨eα.symm ⟨u.1, lt_of_lt_of_le u.2 hs⟩, Or.inr (by simp [inS])⟩,
       fun x ↦ Subtype.ext (by simp),
       fun u ↦ Fin.ext (by simp)⟩
    simp only [β, Fintype.card_prod, Fintype.card_fin, Fintype.card_congr eS, mul_comm]
  let eβ : ∀ c : Fin 5, β c ≃ Fin ((![3 * m, 3 * m, 3 * m, 3 * m, 3 * s] : Fin 5 → ℕ) c) :=
    fun c ↦
      if h : c.1 < 4 then
        Fintype.equivFinOfCardEq (by
          have hval : (![3 * m, 3 * m, 3 * m, 3 * m, 3 * s] : Fin 5 → ℕ) c = 3 * m := by
            fin_cases c <;> simp_all
          rw [hval]; exact hcardLt c h)
      else
        Fintype.equivFinOfCardEq (by
          have hc4 : c = 4 := Fin.ext (by omega)
          subst hc4
          exact hcard4)
  let Q := Σ c : Fin 5, β c
  let valα : Q → α := fun q ↦ q.2.1.1
  let valZ : Q → Fin 3 := fun q ↦ q.2.2
  have hQ_ext : ∀ {q₁ q₂ : Q}, q₁.1 = q₂.1 → valα q₁ = valα q₂ → valZ q₁ = valZ q₂ → q₁ = q₂ := by
    rintro ⟨c₁, ⟨x₁, hx₁⟩, z₁⟩ ⟨c₂, ⟨x₂, hx₂⟩, z₂⟩ hc hα hz
    simp only at hc
    subst hc
    simp only [valα, valZ] at hα hz
    subst hα; subst hz; rfl
  let mkQ4 (f : Fin 5 → α) : (Σ _ : Fin 4, Fin 3) ↪ Q :=
    ⟨fun p ↦ ⟨p.1.castSucc, ⟨f p.1.castSucc, Or.inl p.1.2⟩, p.2⟩,
      fun p₁ p₂ h ↦ by
        have h1 : p₁.1 = p₂.1 := Fin.castSucc_injective 4 (congrArg Sigma.fst h)
        have h2 : p₁.2 = p₂.2 := congrArg valZ h
        exact Sigma.ext h1 (heq_of_eq h2)⟩
  let mkQ5 (f : Fin 5 → α) (hf : inS (f 4)) : (Σ _ : Fin 5, Fin 3) ↪ Q :=
    ⟨fun p ↦ ⟨p.1, ⟨f p.1,
        if h : p.1.1 < 4 then Or.inl h else Or.inr ((show p.1 = 4 from Fin.ext (by omega)) ▸ hf)⟩,
        p.2⟩,
      fun p₁ p₂ h ↦ Sigma.ext (congrArg (fun q : Q ↦ q.1) h) (heq_of_eq (congrArg valZ h))⟩
  have hmkQ4_fst : ∀ f p, (mkQ4 f p).1 = p.1.castSucc := fun _ _ ↦ rfl
  have hmkQ4_α : ∀ f p, valα (mkQ4 f p) = f p.1.castSucc := fun _ _ ↦ rfl
  have hmkQ4_Z : ∀ f p, valZ (mkQ4 f p) = p.2 := fun _ _ ↦ rfl
  have hmkQ5_fst : ∀ f hf p, (mkQ5 f hf p).1 = p.1 := fun _ _ _ ↦ rfl
  have hmkQ5_α : ∀ f hf p, valα (mkQ5 f hf p) = f p.1 := fun _ _ _ ↦ rfl
  have hmkQ5_Z : ∀ f hf p, valZ (mkQ5 f hf p) = p.2 := fun _ _ _ ↦ rfl
  let contrib (f : Fin 5 → α) (q : Q) : Finset (Finset Q) :=
    if hf : inS (f 4) then
      (hc5' q.1 (valZ q)).map (Finset.mapEmbedding (mkQ5 f hf)).toEmbedding
    else if hlt : q.1.1 < 4 then
      (hc4 ⟨q.1.1, hlt⟩ (valZ q)).map (Finset.mapEmbedding (mkQ4 f)).toEmbedding
    else ∅
  have hcontrib_on_f : ∀ f q B, B ∈ contrib f q →
      #B = 3 ∧ (∀ r ∈ B, valα r = f r.1 ∧ r.1 ≠ q.1) ∧
      (∀ r₁ ∈ B, ∀ r₂ ∈ B, r₁ ≠ r₂ → r₁.1 ≠ r₂.1) := by
    intro f q B hB
    dsimp [contrib] at hB
    split_ifs at hB with hf hlt
    · rcases (mem_mapBlocks (mkQ5 f hf)).mp hB with ⟨A, hA, rfl⟩
      refine ⟨by rw [card_map]; exact (hF5'.1 q.1 (valZ q)).2 A hA, fun r hr ↦ ?_,
        fun r₁ hr₁ r₂ hr₂ hrne ↦ ?_⟩
      · rcases mem_map.mp hr with ⟨u, hu, rfl⟩
        have hpart := (isPartitionOf_iff.mp (hF5'.1 q.1 (valZ q)).1).1 A hA
        exact ⟨rfl, (mem_filter.mp (hpart.2 hu)).2⟩
      · rcases mem_map.mp hr₁ with ⟨u₁, hu₁, rfl⟩
        rcases mem_map.mp hr₂ with ⟨u₂, hu₂, rfl⟩
        have hune : u₁ ≠ u₂ := fun h ↦ hrne (congrArg (mkQ5 f hf) h)
        intro heq
        have h12 : u₁.1 = u₂.1 := heq
        have h0 := hF5'.2.2 u₁ u₂ hune
        simp only [h12, ↓reduceIte] at h0
        have hpos : 0 < #(((Finset.univ : Finset (Σ _ : Fin 5, Fin 3)).biUnion
            fun p ↦ hc5' p.1 p.2).filter fun C ↦ u₁ ∈ C ∧ u₂ ∈ C) :=
          card_pos.mpr ⟨A, mem_filter.mpr
            ⟨mem_biUnion.mpr ⟨⟨q.1, valZ q⟩, mem_univ _, hA⟩, hu₁, hu₂⟩⟩
        omega
    · rcases (mem_mapBlocks (mkQ4 f)).mp hB with ⟨A, hA, rfl⟩
      refine ⟨by rw [card_map]; exact (hF4.1 ⟨q.1.1, hlt⟩ (valZ q)).2 A hA, fun r hr ↦ ?_,
        fun r₁ hr₁ r₂ hr₂ hrne ↦ ?_⟩
      · rcases mem_map.mp hr with ⟨u, hu, rfl⟩
        have hne4 : u.1 ≠ ⟨q.1.1, hlt⟩ :=
          (mem_filter.mp (((isPartitionOf_iff.mp (hF4.1 ⟨q.1.1, hlt⟩ (valZ q)).1).1 A hA).2 hu)).2
        exact ⟨rfl, fun h ↦ hne4 (Fin.ext (congrArg (fun x : Fin 5 ↦ x.1) h))⟩
      · rcases mem_map.mp hr₁ with ⟨u₁, hu₁, rfl⟩
        rcases mem_map.mp hr₂ with ⟨u₂, hu₂, rfl⟩
        have hune : u₁ ≠ u₂ := fun h ↦ hrne (congrArg (mkQ4 f) h)
        intro heq
        have h12 : u₁.1 = u₂.1 := Fin.ext (congrArg (fun x : Fin 5 ↦ x.1) heq)
        have h0 := hF4.2.2 u₁ u₂ hune
        simp only [h12, ↓reduceIte] at h0
        have hpos : 0 < #(((Finset.univ : Finset (Σ _ : Fin 4, Fin 3)).biUnion
            fun p ↦ hc4 p.1 p.2).filter fun C ↦ u₁ ∈ C ∧ u₂ ∈ C) :=
          card_pos.mpr ⟨A, mem_filter.mpr
            ⟨mem_biUnion.mpr ⟨⟨⟨q.1.1, hlt⟩, valZ q⟩, mem_univ _, hA⟩, hu₁, hu₂⟩⟩
        omega
    · exact (notMem_empty _ hB).elim
  have hcontrib_disj_f : ∀ {f₁ f₂ : Fin 5 → α} {q₁ q₂ : Q},
      f₁ ∈ tdBlocks → f₂ ∈ tdBlocks → f₁ ≠ f₂ → Disjoint (contrib f₁ q₁) (contrib f₂ q₂) := by
    intro f₁ f₂ q₁ q₂ hf₁ hf₂ hfne
    rw [disjoint_left]
    intro B hB₁ hB₂
    obtain ⟨hcardB, hon₁, hgrp₁⟩ := hcontrib_on_f f₁ q₁ B hB₁
    obtain ⟨_, hon₂, _⟩ := hcontrib_on_f f₂ q₂ B hB₂
    obtain ⟨r₁, hr₁, r₂, hr₂, hrne⟩ := one_lt_card.mp (by omega : 1 < #B)
    have h12 : r₁.1 ≠ r₂.1 := hgrp₁ r₁ hr₁ r₂ hr₂ hrne
    obtain ⟨g, _, huniq⟩ := hTD r₁.1 r₂.1 h12 (valα r₁) (valα r₂)
    have h1 := huniq f₁ ⟨hf₁, (hon₁ r₁ hr₁).1.symm, (hon₁ r₂ hr₂).1.symm⟩
    have h2 := huniq f₂ ⟨hf₂, (hon₂ r₁ hr₁).1.symm, (hon₂ r₂ hr₂).1.symm⟩
    exact hfne (h1.trans h2.symm)
  have hcontrib_disj_q : ∀ {f : Fin 5 → α} {q₁ q₂ : Q},
      f q₁.1 = valα q₁ → f q₂.1 = valα q₂ → q₁ ≠ q₂ → Disjoint (contrib f q₁) (contrib f q₂) := by
    intro f q₁ q₂ hq₁ hq₂ hqne
    have hpne : (⟨q₁.1, valZ q₁⟩ : Σ _ : Fin 5, Fin 3) ≠ ⟨q₂.1, valZ q₂⟩ := fun h ↦ by
      have h1 : q₁.1 = q₂.1 := congrArg (fun p : Σ _ : Fin 5, Fin 3 ↦ p.1) h
      exact hqne (hQ_ext h1 (by rw [← hq₁, ← hq₂, h1]) (eq_of_heq (Sigma.mk.inj h).2))
    dsimp [contrib]
    split_ifs with hf h1 h2
    · rw [disjoint_left]
      intro B hB₁ hB₂
      rcases (mem_mapBlocks (mkQ5 f hf)).mp hB₁ with ⟨A₁, hA₁, rfl⟩
      rcases (mem_mapBlocks (mkQ5 f hf)).mp hB₂ with ⟨A₂, hA₂, hEq⟩
      have hAeq : A₁ = A₂ := (Finset.mapEmbedding (mkQ5 f hf)).injective hEq.symm
      exact disjoint_left.mp (hF5'.2.1 ⟨q₁.1, valZ q₁⟩ ⟨q₂.1, valZ q₂⟩ hpne) hA₁ (hAeq ▸ hA₂)
    · have hpne4 : (⟨⟨q₁.1.1, h1⟩, valZ q₁⟩ : Σ _ : Fin 4, Fin 3) ≠ ⟨⟨q₂.1.1, h2⟩, valZ q₂⟩ :=
        fun h ↦ hpne (Sigma.ext (Fin.ext (congrArg (fun p : Σ _ : Fin 4, Fin 3 ↦ p.1.1) h))
          (Sigma.mk.inj h).2)
      rw [disjoint_left]
      intro B hB₁ hB₂
      rcases (mem_mapBlocks (mkQ4 f)).mp hB₁ with ⟨A₁, hA₁, rfl⟩
      rcases (mem_mapBlocks (mkQ4 f)).mp hB₂ with ⟨A₂, hA₂, hEq⟩
      have hAeq : A₁ = A₂ := (Finset.mapEmbedding (mkQ4 f)).injective hEq.symm
      exact disjoint_left.mp (hF4.2.1 _ _ hpne4) hA₁ (hAeq ▸ hA₂)
    · exact disjoint_empty_right _
    · exact disjoint_empty_left _
    · exact disjoint_empty_left _
  let hcOut : (c : Fin 5) → β c → Finset (Finset Q) := fun c b ↦
    (tdBlocks.filter fun f ↦ f c = valα ⟨c, b⟩).biUnion fun f ↦ contrib f ⟨c, b⟩
  have hQ_inS : ∀ q : Q, ¬ q.1.1 < 4 → inS (valα q) := fun q hlt ↦ q.2.1.2.resolve_left hlt
  refine existsSimpleThreeFrame_of_fiberEquiv eβ hcOut ?_ ?_ ?_
  · intro c b
    let q : Q := ⟨c, b⟩
    have hparts : ∀ f ∈ tdBlocks.filter (fun f ↦ f c = valα q),
        IsPartitionOf (Finset.univ.filter fun r : Q ↦ r.1 ≠ c ∧ valα r = f r.1) (contrib f q) := by
      intro f hf
      have hfval : f c = valα q := (mem_filter.mp hf).2
      dsimp [contrib]
      split_ifs with h4 hlt
      · have hmap := isPartitionOf_map (mkQ5 f h4) (hF5'.1 c (valZ q)).1
        have hS : (Finset.univ.filter fun u : Σ _ : Fin 5, Fin 3 ↦ u.1 ≠ c).map (mkQ5 f h4) =
            Finset.univ.filter fun r : Q ↦ r.1 ≠ c ∧ valα r = f r.1 := by
          ext r
          simp only [mem_map, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨u, hu, rfl⟩
            exact ⟨hu, rfl⟩
          · rintro ⟨hrc, hrα⟩
            refine ⟨⟨r.1, valZ r⟩, hrc, hQ_ext rfl hrα.symm rfl⟩
        rwa [hS] at hmap
      · have hmap := isPartitionOf_map (mkQ4 f) (hF4.1 ⟨c.1, hlt⟩ (valZ q)).1
        have hS : (Finset.univ.filter fun u : Σ _ : Fin 4, Fin 3 ↦ u.1 ≠ ⟨c.1, hlt⟩).map (mkQ4 f) =
            Finset.univ.filter fun r : Q ↦ r.1 ≠ c ∧ valα r = f r.1 := by
          ext r
          simp only [mem_map, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨u, hu, rfl⟩
            exact ⟨fun h ↦ hu (Fin.ext (congrArg (fun x : Fin 5 ↦ x.1) h)), rfl⟩
          · rintro ⟨hrc, hrα⟩
            have hrlt : r.1.1 < 4 := by
              by_contra hge
              have hr4 : r.1 = 4 := Fin.ext (by change r.1.1 = 4; omega)
              exact h4 (hr4 ▸ hrα ▸ hQ_inS r hge)
            refine ⟨⟨⟨r.1.1, hrlt⟩, valZ r⟩,
              fun h ↦ hrc (Fin.ext (congrArg (fun x : Fin 4 ↦ x.1) h)),
              hQ_ext (Fin.ext rfl) hrα.symm rfl⟩
        rwa [hS] at hmap
      · exfalso
        change ¬c.1 < 4 at hlt
        have hc4 : c = 4 := Fin.ext (by change c.1 = 4; omega)
        exact h4 (hc4 ▸ hfval ▸ hQ_inS q hlt)
    have hdisjF : ((tdBlocks.filter fun f ↦ f c = valα q : Finset (Fin 5 → α)) :
        Set (Fin 5 → α)).PairwiseDisjoint
        fun f ↦ Finset.univ.filter fun r : Q ↦ r.1 ≠ c ∧ valα r = f r.1 := by
      intro f₁ hf₁ f₂ hf₂ hfne
      rw [Function.onFun, disjoint_left]
      intro r hr₁ hr₂
      rcases mem_filter.mp hr₁ with ⟨_, hrc, hr₁α⟩
      rcases mem_filter.mp hr₂ with ⟨_, _, hr₂α⟩
      obtain ⟨g, _, huniq⟩ := hTD c r.1 hrc.symm (valα q) (valα r)
      have h1 := huniq f₁ ⟨(mem_filter.mp hf₁).1, (mem_filter.mp hf₁).2, hr₁α.symm⟩
      have h2 := huniq f₂ ⟨(mem_filter.mp hf₂).1, (mem_filter.mp hf₂).2, hr₂α.symm⟩
      exact hfne (h1.trans h2.symm)
    have hunion : (tdBlocks.filter fun f ↦ f c = valα q).biUnion
        (fun f ↦ Finset.univ.filter fun r : Q ↦ r.1 ≠ c ∧ valα r = f r.1) =
        Finset.univ.filter fun r : Q ↦ r.1 ≠ c := by
      ext r
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨_, _, hrc, _⟩; exact hrc
      · intro hrc
        obtain ⟨f, ⟨hf, hfc, hfr⟩, _⟩ := hTD c r.1 hrc.symm (valα q) (valα r)
        exact ⟨f, ⟨hf, hfc⟩, hrc, hfr.symm⟩
    refine ⟨hunion ▸ isPartitionOf_biUnion _ _ _ hdisjF hparts, fun B hB ↦ ?_⟩
    rcases mem_biUnion.mp hB with ⟨f, _, hBf⟩
    exact (hcontrib_on_f f q B hBf).1
  · intro q₁ q₂ hne
    simp only [hcOut]
    rw [disjoint_biUnion_left]
    intro f₁ hf₁
    rw [disjoint_biUnion_right]
    intro f₂ hf₂
    by_cases hf : f₁ = f₂
    · subst hf
      exact hcontrib_disj_q (mem_filter.mp hf₁).2 (mem_filter.mp hf₂).2 hne
    · exact hcontrib_disj_f (mem_filter.mp hf₁).1 (mem_filter.mp hf₂).1 hf
  · intro q₁ q₂ hqne
    let allB := (Finset.univ : Finset Q).biUnion fun q ↦ hcOut q.1 q.2
    split_ifs with hfst
    · refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun B hB ↦ ?_)
      rcases mem_filter.mp hB with ⟨hBall, h1, h2⟩
      rcases mem_biUnion.mp hBall with ⟨r, _, hBr⟩
      rcases mem_biUnion.mp hBr with ⟨f, _, hBf⟩
      exact (hcontrib_on_f f r B hBf).2.2 q₁ h1 q₂ h2 hqne hfst
    · obtain ⟨f, ⟨hf, hf1, hf2⟩, huniq⟩ := hTD q₁.1 q₂.1 hfst (valα q₁) (valα q₂)
      by_cases h4 : inS (f 4)
      · have hfilt : allB.filter (fun B ↦ q₁ ∈ B ∧ q₂ ∈ B) =
            (((Finset.univ : Finset (Σ _ : Fin 5, Fin 3)).biUnion fun u ↦ hc5' u.1 u.2).filter
              fun A ↦ (⟨q₁.1, valZ q₁⟩ : Σ _ : Fin 5, Fin 3) ∈ A ∧
                (⟨q₂.1, valZ q₂⟩ : Σ _ : Fin 5, Fin 3) ∈ A).map
              (Finset.mapEmbedding (mkQ5 f h4)).toEmbedding := by
          ext B
          simp only [allB, hcOut, mem_filter, mem_biUnion, mem_univ, true_and, mem_mapBlocks]
          constructor
          · rintro ⟨⟨r, f', ⟨hf', hfr⟩, hB⟩, h1, h2⟩
            obtain ⟨_, hon, _⟩ := hcontrib_on_f f' r B hB
            have hff : f' = f := huniq f' ⟨hf', (hon q₁ h1).1.symm, (hon q₂ h2).1.symm⟩
            subst f'
            simp only [contrib, h4, ↓reduceDIte, mem_mapBlocks] at hB
            rcases hB with ⟨A, hA, rfl⟩
            refine ⟨A, ⟨⟨⟨r.1, valZ r⟩, hA⟩, ?_, ?_⟩, rfl⟩
            · rcases mem_map.mp h1 with ⟨u, hu, huq⟩
              have hEq : u = ⟨q₁.1, valZ q₁⟩ :=
                Sigma.ext (congrArg (fun x : Q ↦ x.1) huq)
                  (heq_of_eq (by rw [← hmkQ5_Z f h4 u, huq]))
              exact hEq ▸ hu
            · rcases mem_map.mp h2 with ⟨u, hu, huq⟩
              have hEq : u = ⟨q₂.1, valZ q₂⟩ :=
                Sigma.ext (congrArg (fun x : Q ↦ x.1) huq)
                  (heq_of_eq (by rw [← hmkQ5_Z f h4 u, huq]))
              exact hEq ▸ hu
          · rintro ⟨A, ⟨⟨u, hA⟩, hu₁, hu₂⟩, rfl⟩
            let r : Q := mkQ5 f h4 u
            have hfr : f r.1 = valα r := rfl
            refine ⟨⟨r, f, ⟨hf, hfr⟩, ?_⟩, ?_, ?_⟩
            · simp only [contrib, h4, ↓reduceDIte, mem_mapBlocks, r]
              exact ⟨A, hA, rfl⟩
            · exact mem_map.mpr ⟨⟨q₁.1, valZ q₁⟩, hu₁, hQ_ext rfl hf1 rfl⟩
            · exact mem_map.mpr ⟨⟨q₂.1, valZ q₂⟩, hu₂, hQ_ext rfl hf2 rfl⟩
        rw [hfilt, card_map]
        have hune : (⟨q₁.1, valZ q₁⟩ : Σ _ : Fin 5, Fin 3) ≠ ⟨q₂.1, valZ q₂⟩ :=
          fun h ↦ hfst (congrArg (fun p : Σ _ : Fin 5, Fin 3 ↦ p.1) h)
        simpa [hfst] using hF5'.2.2 ⟨q₁.1, valZ q₁⟩ ⟨q₂.1, valZ q₂⟩ hune
      · have hlt1 : q₁.1.1 < 4 := by
          by_contra hge
          have hq4 : q₁.1 = 4 := Fin.ext (by change q₁.1.1 = 4; omega)
          exact h4 (hq4 ▸ hf1 ▸ hQ_inS q₁ hge)
        have hlt2 : q₂.1.1 < 4 := by
          by_contra hge
          have hq4 : q₂.1 = 4 := Fin.ext (by change q₂.1.1 = 4; omega)
          exact h4 (hq4 ▸ hf2 ▸ hQ_inS q₂ hge)
        let u₁ : Σ _ : Fin 4, Fin 3 := ⟨⟨q₁.1.1, hlt1⟩, valZ q₁⟩
        let u₂ : Σ _ : Fin 4, Fin 3 := ⟨⟨q₂.1.1, hlt2⟩, valZ q₂⟩
        have hfilt : allB.filter (fun B ↦ q₁ ∈ B ∧ q₂ ∈ B) =
            (((Finset.univ : Finset (Σ _ : Fin 4, Fin 3)).biUnion fun u ↦ hc4 u.1 u.2).filter
              fun A ↦ u₁ ∈ A ∧ u₂ ∈ A).map
              (Finset.mapEmbedding (mkQ4 f)).toEmbedding := by
          ext B
          simp only [allB, hcOut, mem_filter, mem_biUnion, mem_univ, true_and, mem_mapBlocks]
          constructor
          · rintro ⟨⟨r, f', ⟨hf', hfr⟩, hB⟩, h1, h2⟩
            obtain ⟨_, hon, _⟩ := hcontrib_on_f f' r B hB
            have hff : f' = f := huniq f' ⟨hf', (hon q₁ h1).1.symm, (hon q₂ h2).1.symm⟩
            subst f'
            have hrlt : r.1.1 < 4 := by
              by_contra hge
              have hr4 : r.1 = 4 := Fin.ext (by omega)
              exact h4 (hr4 ▸ hfr ▸ hQ_inS r hge)
            simp only [contrib, h4, hrlt, ↓reduceDIte, mem_mapBlocks] at hB
            rcases hB with ⟨A, hA, rfl⟩
            refine ⟨A, ⟨⟨⟨⟨r.1.1, hrlt⟩, valZ r⟩, hA⟩, ?_, ?_⟩, rfl⟩
            · rcases mem_map.mp h1 with ⟨u, hu, huq⟩
              have hEq : u = u₁ := Sigma.ext (Fin.ext (congrArg (fun x : Q ↦ x.1.1) huq))
                (heq_of_eq (by rw [← hmkQ4_Z f u, huq]))
              exact hEq ▸ hu
            · rcases mem_map.mp h2 with ⟨u, hu, huq⟩
              have hEq : u = u₂ := Sigma.ext (Fin.ext (congrArg (fun x : Q ↦ x.1.1) huq))
                (heq_of_eq (by rw [← hmkQ4_Z f u, huq]))
              exact hEq ▸ hu
          · rintro ⟨A, ⟨⟨u, hA⟩, hu₁, hu₂⟩, rfl⟩
            let r : Q := mkQ4 f u
            have hfr : f r.1 = valα r := rfl
            have hrlt : r.1.1 < 4 := u.1.2
            refine ⟨⟨r, f, ⟨hf, hfr⟩, ?_⟩, ?_, ?_⟩
            · simp only [contrib, h4, hrlt, ↓reduceDIte, mem_mapBlocks, r]
              exact ⟨A, hA, rfl⟩
            · exact mem_map.mpr ⟨u₁, hu₁, hQ_ext (Fin.ext rfl) hf1 rfl⟩
            · exact mem_map.mpr ⟨u₂, hu₂, hQ_ext (Fin.ext rfl) hf2 rfl⟩
        rw [hfilt, card_map]
        have h12 : u₁.1 ≠ u₂.1 := fun h ↦
          hfst (Fin.ext (by simpa [u₁, u₂] using congrArg Fin.val h))
        have hune : u₁ ≠ u₂ := fun h ↦ h12 (congrArg Sigma.fst h)
        simpa [h12] using hF4.2.2 u₁ u₂ hune

/-- **Recursive `HRTS` Step**: if `HasTD5 m`, $s \le m$, `ExistsHRTS3 (3 * m)`, and
`ExistsHRTS3 (3 * s)`, then `ExistsHRTS3 (3 * (4 * m + s))`. -/
theorem existsHRTS3_three_mul_four_mul_add {m s : ℕ} (hTD : HasTD5 m) (hs : s ≤ m)
    (hm : ExistsHRTS3 (3 * m)) (hsH : ExistsHRTS3 (3 * s)) :
    ExistsHRTS3 (3 * (4 * m + s)) := by
  have hsum : (∑ i : Fin 5, (![3 * m, 3 * m, 3 * m, 3 * m, 3 * s] : Fin 5 → ℕ) i) =
      3 * (4 * m + s) := by
    simp [Fin.sum_univ_five]; ring
  rw [← hsum]
  refine existsHRTS3_of_frame _ (existsSimpleThreeFrame_of_hasTD5 hTD hs) fun i ↦ ?_
  fin_cases i
  · exact hm
  · exact hm
  · exact hm
  · exact hm
  · exact hsH

/-- **Recursive `RTS` Step**: if `HasTD5 m`, $s \le m$, `ExistsRTS2 (3 * (m + 1))`,
`ExistsHRTS3 (3 * m)`, and `ExistsHRTS3 (3 * s)`, then `ExistsRTS2 (3 * (4 * m + s + 1))`. -/
theorem existsRTS2_three_mul_four_mul_add_succ {m s : ℕ} (hTD : HasTD5 m) (hs : s ≤ m)
    (hmR : ExistsRTS2 (3 * (m + 1))) (hmH : ExistsHRTS3 (3 * m))
    (hsH : ExistsHRTS3 (3 * s)) :
    ExistsRTS2 (3 * (4 * m + s + 1)) := by
  have hsum : (∑ i : Fin 5, (![3 * m, 3 * m, 3 * m, 3 * m, 3 * s] : Fin 5 → ℕ) i) + 3 =
      3 * (4 * m + s + 1) := by
    simp [Fin.sum_univ_five]; ring
  rw [← hsum]
  refine existsRTS2_of_frame _ 0 (existsSimpleThreeFrame_of_hasTD5 hTD hs)
    (by simpa [mul_add] using hmR) fun i hi ↦ ?_
  fin_cases i
  · exact absurd rfl hi
  · exact hmH
  · exact hmH
  · exact hmH
  · exact hsH

end TD5Inflation

end PaperLib.BlockDesign
