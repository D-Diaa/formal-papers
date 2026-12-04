module

public import PaperLib.AlgebraicTopology.Homotopy.PointedRetract

import Mathlib.Data.Fintype.Card

/-!
# Iterated Smash-Wedge Doubling and Binomial Smash-Power Retracts

Point-set iterated smash-wedge doubling and binomial splitting theorems on compact Hausdorff
pointed spaces `(Y, y₀)`.

## Main declarations

* `TauCeti.iteratedWedgeSmashPowRetract`: if `⋁_{Fin c} Σ^d Y` is a pointed homotopy retract of
  `Σ^a (Y^{\wedge (m + 1)})`, then `⋁_{Fin (c^s)} Σ^{s * d} Y` is a pointed homotopy retract of
  `Σ^{s * a} (Y^{\wedge (s * m + 1)})`.
* `TauCeti.iteratedShiftedWedgeSmashPowRetract`: non-uniform shift family version for
  `⋁_{i : Fin r} Σ^{d i} P ↪ P^{\wedge (m + 1)}`.
* `TauCeti.binomialSmashPowRetract` & `TauCeti.binomialSmashPowRetract_of_le`: binomial splitting
  extracting `Nat.choose (j + k) j` summands of `Σ^{j * d₁ + k * d₂} P` from
  `P^{\wedge ((j + k) * m + 1)}`.
* `TauCeti.iteratedWedgeSmashPowRetract_hasAddRetract`: degree-`n` homotopy abelian group retract
  corollary combining `iteratedWedgeSmashPowRetract` with `hasAddRetract_fin_homotopyAbGroup_wedge`.
-/

public section

noncomputable section

open Topology

universe u

namespace TauCeti

private def homeoOfMaps {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (g : C(B, A)) (hl : ∀ a, g (f a) = a) (hr : ∀ b, f (g b) = b) : A ≃ₜ B :=
  ⟨⟨f, g, hl, hr⟩, f.continuous, g.continuous⟩

private theorem retract_wedge_unique {ι : Type*} [Unique ι] {X : Type u} [TopologicalSpace X]
    (x₀ : X) :
    PointedHomotopyRetract (WedgeSum (fun _ : ι ↦ x₀)) (WedgeSum.base (fun _ : ι ↦ x₀)) X x₀ :=
  PointedHomotopyRetract.of_homeomorph
    (homeoOfMaps (WedgeSum.proj (fun _ : ι ↦ x₀) default) (WedgeSum.incl (fun _ : ι ↦ x₀) default)
      (fun w ↦ by
        induction w using WedgeSum.ind with
        | base => simp
        | incl i z => rw [Unique.eq_default i]; simp)
      (WedgeSum.proj_incl_self (x := fun _ : ι ↦ x₀) default))
    (WedgeSum.proj_base (x := fun _ : ι ↦ x₀) default)

private theorem retract_cast_susp {X : Type u} [TopologicalSpace X] (x₀ : X) {n₁ n₂ : ℕ}
    (h : n₁ = n₂) :
    PointedHomotopyRetract (IterReducedSuspension X x₀ n₁) (IterReducedSuspension.basepoint x₀ n₁)
      (IterReducedSuspension X x₀ n₂) (IterReducedSuspension.basepoint x₀ n₂) :=
  h ▸ PointedHomotopyRetract.refl _ _

private theorem retract_cast_smashPow {X : Type u} [TopologicalSpace X] (x₀ : X) {n₁ n₂ : ℕ}
    (h : n₁ = n₂) :
    PointedHomotopyRetract (SmashPow X x₀ n₁) (SmashPow.basepoint x₀ n₁)
      (SmashPow X x₀ n₂) (SmashPow.basepoint x₀ n₂) :=
  h ▸ PointedHomotopyRetract.refl _ _

private theorem retract_cast_susp_smashPow {X : Type u} [TopologicalSpace X] (x₀ : X)
    {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) :
    PointedHomotopyRetract
      (IterReducedSuspension (SmashPow X x₀ m₁) (SmashPow.basepoint x₀ m₁) n₁)
      (IterReducedSuspension.basepoint (SmashPow.basepoint x₀ m₁) n₁)
      (IterReducedSuspension (SmashPow X x₀ m₂) (SmashPow.basepoint x₀ m₂) n₂)
      (IterReducedSuspension.basepoint (SmashPow.basepoint x₀ m₂) n₂) := by
  subst hm hn; exact PointedHomotopyRetract.refl _ _

private def smashPowSplitLeftHomeomorph {X : Type u} [TopologicalSpace X] (x₀ : X) (m : ℕ) :
    SmashPow X x₀ (m + 1) ≃ₜ SmashProduct X x₀ (SmashPow X x₀ m) (SmashPow.basepoint x₀ m) :=
  (SmashPow.succHomeomorph x₀ m).trans (SmashProduct.commHomeomorph (SmashPow.basepoint x₀ m) x₀)

private theorem smashPowSplitLeftHomeomorph_basepoint {X : Type u} [TopologicalSpace X]
    (x₀ : X) (m : ℕ) : smashPowSplitLeftHomeomorph x₀ m (SmashPow.basepoint x₀ (m + 1)) =
      SmashProduct.basepoint x₀ (SmashPow.basepoint x₀ m) := by
  simp [smashPowSplitLeftHomeomorph]

/-- **Iterated smash-wedge doubling retract (general suspension shift).**
For a compact Hausdorff pointed space `(Y, y₀)` and parameters `a d c m : ℕ`, if the `c`-fold
wedge `⋁_{Fin c} Σ^d Y` is a pointed homotopy retract of `Σ^a (Y^{\wedge (m + 1)})`, then for
every `s : ℕ`, the `c^s`-fold wedge `⋁_{Fin (c^s)} Σ^{s * d} Y` is a pointed homotopy retract of
`Σ^{s * a} (Y^{\wedge (s * m + 1)})`. -/
theorem iteratedWedgeSmashPowRetract {Y : Type u} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] (y₀ : Y) (a d c m : ℕ)
    (hbase : PointedHomotopyRetract
      (WedgeSum (fun _ : Fin c ↦ IterReducedSuspension.basepoint y₀ d))
      (WedgeSum.base (fun _ : Fin c ↦ IterReducedSuspension.basepoint y₀ d))
      (IterReducedSuspension (SmashPow Y y₀ (m + 1)) (SmashPow.basepoint y₀ (m + 1)) a)
      (IterReducedSuspension.basepoint (SmashPow.basepoint y₀ (m + 1)) a)) :
    ∀ s : ℕ, PointedHomotopyRetract
      (WedgeSum (fun _ : Fin (c ^ s) ↦ IterReducedSuspension.basepoint y₀ (s * d)))
      (WedgeSum.base (fun _ : Fin (c ^ s) ↦ IterReducedSuspension.basepoint y₀ (s * d)))
      (IterReducedSuspension (SmashPow Y y₀ (s * m + 1)) (SmashPow.basepoint y₀ (s * m + 1))
        (s * a))
      (IterReducedSuspension.basepoint (SmashPow.basepoint y₀ (s * m + 1)) (s * a))
  | 0 => by
    rw [pow_zero, zero_mul, zero_mul, zero_mul, zero_add]
    exact (((retract_wedge_unique (ι := Fin 1) (IterReducedSuspension.basepoint y₀ 0)).trans
      (.of_homeomorph (IterReducedSuspension.zeroHomeomorph y₀)
        (IterReducedSuspension.zeroHomeomorph_basepoint y₀))).trans
      (.of_homeomorph_symm (SmashPow.oneHomeomorph y₀)
        (SmashPow.oneHomeomorph_basepoint y₀))).trans
      (.of_homeomorph_symm (IterReducedSuspension.zeroHomeomorph (SmashPow.basepoint y₀ 1))
        (IterReducedSuspension.zeroHomeomorph_basepoint (SmashPow.basepoint y₀ 1)))
  | s + 1 => by
    have ih := iteratedWedgeSmashPowRetract y₀ a d c m hbase s
    have hstep := (ih.smashLeft (SmashPow Y y₀ m) (SmashPow.basepoint y₀ m)).iterReducedSuspension a
    have hrhs := (((PointedHomotopyRetract.of_homeomorph
        (IterReducedSuspension.congrHomeomorph
          (SmashProduct.iterReducedSuspensionLeftHomeomorph
            (SmashPow.basepoint y₀ (s * m + 1)) (SmashPow.basepoint y₀ m) (s * a))
          (SmashProduct.iterReducedSuspensionLeftHomeomorph_basepoint ..) a)
        (IterReducedSuspension.congrHomeomorph_basepoint ..)).trans
      (.of_homeomorph (IterReducedSuspension.addHomeomorph
          (SmashProduct.basepoint (SmashPow.basepoint y₀ (s * m + 1)) (SmashPow.basepoint y₀ m))
          (s * a) a)
        (IterReducedSuspension.addHomeomorph_basepoint ..))).trans
      (.of_homeomorph (IterReducedSuspension.congrHomeomorph
          (SmashPow.addHomeomorph y₀ (s * m + 1) m)
          (SmashPow.addHomeomorph_basepoint y₀ (s * m + 1) m) (s * a + a))
        (IterReducedSuspension.congrHomeomorph_basepoint ..))).trans
      (retract_cast_susp_smashPow y₀
        (by ring : s * m + 1 + m = (s + 1) * m + 1)
        (by ring : s * a + a = (s + 1) * a))
    have hlhs := (PointedHomotopyRetract.of_homeomorph_symm
        (IterReducedSuspension.wedgeHomeomorph
          (fun _ : Fin (c ^ s) ↦ SmashProduct.basepoint
            (IterReducedSuspension.basepoint y₀ (s * d)) (SmashPow.basepoint y₀ m)) a)
        (IterReducedSuspension.wedgeHomeomorph_basepoint ..)).trans
      (.of_homeomorph_symm (IterReducedSuspension.congrHomeomorph
          (SmashProduct.wedgeLeftHomeomorph
            (fun _ : Fin (c ^ s) ↦ IterReducedSuspension.basepoint y₀ (s * d))
            (SmashPow.basepoint y₀ m))
          (SmashProduct.wedgeLeftHomeomorph_basepoint ..) a)
        (IterReducedSuspension.congrHomeomorph_basepoint ..))
    have hsum := (((((hbase.iterReducedSuspension (s * d)).trans
      (.of_homeomorph (IterReducedSuspension.addHomeomorph
          (SmashPow.basepoint y₀ (m + 1)) a (s * d))
        (IterReducedSuspension.addHomeomorph_basepoint ..))).trans
      (retract_cast_susp (SmashPow.basepoint y₀ (m + 1)) (Nat.add_comm a (s * d)))).trans
      (.of_homeomorph (IterReducedSuspension.congrHomeomorph
          (smashPowSplitLeftHomeomorph y₀ m) (smashPowSplitLeftHomeomorph_basepoint y₀ m)
          (s * d + a))
        (IterReducedSuspension.congrHomeomorph_basepoint ..))).trans
      (.of_homeomorph_symm (IterReducedSuspension.addHomeomorph
          (SmashProduct.basepoint y₀ (SmashPow.basepoint y₀ m)) (s * d) a)
        (IterReducedSuspension.addHomeomorph_basepoint ..))).trans
      (.of_homeomorph_symm (IterReducedSuspension.congrHomeomorph
          (SmashProduct.iterReducedSuspensionLeftHomeomorph y₀ (SmashPow.basepoint y₀ m) (s * d))
          (SmashProduct.iterReducedSuspensionLeftHomeomorph_basepoint ..) a)
        (IterReducedSuspension.congrHomeomorph_basepoint ..))
    have hinner := ((PointedHomotopyRetract.wedgeMap fun _ : Fin c ↦
        retract_cast_susp y₀ (by ring : (s + 1) * d = d + s * d)).trans
      (.of_homeomorph_symm (WedgeSum.congrHomeomorph
          (fun _ : Fin c ↦ IterReducedSuspension.addHomeomorph y₀ d (s * d))
          (fun _ : Fin c ↦ IterReducedSuspension.addHomeomorph_basepoint y₀ d (s * d)))
        (WedgeSum.congrHomeomorph_base ..))).trans
      (.of_homeomorph_symm (IterReducedSuspension.wedgeHomeomorph
          (fun _ : Fin c ↦ IterReducedSuspension.basepoint y₀ d) (s * d))
        (IterReducedSuspension.wedgeHomeomorph_basepoint ..))
    let eIdx : Fin (c ^ (s + 1)) ≃ Σ _ : Fin (c ^ s), Fin c :=
      (finCongr (pow_succ c s)).trans (finProdFinEquiv.symm.trans (Equiv.sigmaEquivProd _ _).symm)
    let fam : Fin (c ^ s) → Fin c → IterReducedSuspension Y y₀ ((s + 1) * d) :=
      fun _ _ ↦ IterReducedSuspension.basepoint y₀ ((s + 1) * d)
    have hflat := (PointedHomotopyRetract.of_homeomorph
        (WedgeSum.equivHomeomorph (fun p : Σ _ : Fin (c ^ s), Fin c ↦ fam p.1 p.2) eIdx)
        (WedgeSum.equivHomeomorph_base ..)).trans
      (.of_homeomorph_symm (WedgeSum.sigmaHomeomorph fam) (WedgeSum.sigmaHomeomorph_base fam))
    exact ((hflat.trans (.wedgeMap fun _ : Fin (c ^ s) ↦ hinner.trans hsum)).trans hlhs).trans
      (hstep.trans hrhs)

/-- **Iterated non-uniform smash-wedge retract.**
For a compact Hausdorff pointed space `(P, p₀)` and a finite shift family `d : Fin r → ℕ`, if
`⋁_{i : Fin r} Σ^{d i} P` is a pointed homotopy retract of `P^{\wedge (m + 1)}`, then for every
`s : ℕ`, the `r^s`-summand wedge `⋁_{f : Fin s → Fin r} Σ^{∑ q, d (f q)} P` is a pointed homotopy
retract of `P^{\wedge (s * m + 1)}`. -/
theorem iteratedShiftedWedgeSmashPowRetract {P : Type u} [TopologicalSpace P] [CompactSpace P]
    [T2Space P] (p₀ : P) {r : ℕ} (d : Fin r → ℕ) (m : ℕ)
    (hbase : PointedHomotopyRetract
      (WedgeSum (fun i : Fin r ↦ IterReducedSuspension.basepoint p₀ (d i)))
      (WedgeSum.base (fun i : Fin r ↦ IterReducedSuspension.basepoint p₀ (d i)))
      (SmashPow P p₀ (m + 1)) (SmashPow.basepoint p₀ (m + 1))) :
    ∀ s : ℕ, PointedHomotopyRetract
      (WedgeSum (fun f : Fin s → Fin r ↦
        IterReducedSuspension.basepoint p₀ (∑ q : Fin s, d (f q))))
      (WedgeSum.base (fun f : Fin s → Fin r ↦
        IterReducedSuspension.basepoint p₀ (∑ q : Fin s, d (f q))))
      (SmashPow P p₀ (s * m + 1)) (SmashPow.basepoint p₀ (s * m + 1))
  | 0 => by
    rw [zero_mul, zero_add]
    exact (((PointedHomotopyRetract.wedgeMap fun f : Fin 0 → Fin r ↦
        retract_cast_susp p₀ (Fin.sum_univ_zero fun q ↦ d (f q))).trans
      (retract_wedge_unique (ι := Fin 0 → Fin r) (IterReducedSuspension.basepoint p₀ 0))).trans
      (.of_homeomorph (IterReducedSuspension.zeroHomeomorph p₀)
        (IterReducedSuspension.zeroHomeomorph_basepoint p₀))).trans
      (.of_homeomorph_symm (SmashPow.oneHomeomorph p₀) (SmashPow.oneHomeomorph_basepoint p₀))
  | s + 1 => by
    have ih := iteratedShiftedWedgeSmashPowRetract p₀ d m hbase s
    have hstep := ih.smashLeft (SmashPow P p₀ m) (SmashPow.basepoint p₀ m)
    have hrhs := (PointedHomotopyRetract.of_homeomorph
        (SmashPow.addHomeomorph p₀ (s * m + 1) m)
        (SmashPow.addHomeomorph_basepoint p₀ (s * m + 1) m)).trans
      (retract_cast_smashPow p₀ (by ring : s * m + 1 + m = (s + 1) * m + 1))
    have hlhs := PointedHomotopyRetract.of_homeomorph_symm
      (SmashProduct.wedgeLeftHomeomorph
        (fun f : Fin s → Fin r ↦ IterReducedSuspension.basepoint p₀ (∑ q : Fin s, d (f q)))
        (SmashPow.basepoint p₀ m))
      (SmashProduct.wedgeLeftHomeomorph_basepoint ..)
    have hsummand (g : Fin s → Fin r) :=
      let S := ∑ q : Fin s, d (g q)
      ((((PointedHomotopyRetract.of_homeomorph_symm
          (WedgeSum.congrHomeomorph
            (fun i : Fin r ↦ IterReducedSuspension.addHomeomorph p₀ (d i) S)
            (fun i : Fin r ↦ IterReducedSuspension.addHomeomorph_basepoint p₀ (d i) S))
          (WedgeSum.congrHomeomorph_base ..)).trans
        (.of_homeomorph_symm (IterReducedSuspension.wedgeHomeomorph
            (fun i : Fin r ↦ IterReducedSuspension.basepoint p₀ (d i)) S)
          (IterReducedSuspension.wedgeHomeomorph_basepoint ..))).trans
        (hbase.iterReducedSuspension S)).trans
        (.of_homeomorph (IterReducedSuspension.congrHomeomorph
            (smashPowSplitLeftHomeomorph p₀ m) (smashPowSplitLeftHomeomorph_basepoint p₀ m) S)
          (IterReducedSuspension.congrHomeomorph_basepoint ..))).trans
        (.of_homeomorph_symm
          (SmashProduct.iterReducedSuspensionLeftHomeomorph p₀ (SmashPow.basepoint p₀ m) S)
          (SmashProduct.iterReducedSuspensionLeftHomeomorph_basepoint ..))
    let eFn : (Fin (s + 1) → Fin r) ≃ Σ _ : Fin s → Fin r, Fin r :=
      ⟨fun f ↦ ⟨fun q ↦ f q.succ, f 0⟩, fun p ↦ Fin.cons p.2 p.1,
        fun f ↦ funext (Fin.cases (by simp) (by simp)), fun ⟨_, _⟩ ↦ by ext <;> simp⟩
    let fam := fun (g : Fin s → Fin r) (i : Fin r) ↦
      IterReducedSuspension.basepoint p₀ (d i + ∑ q : Fin s, d (g q))
    have hreidx := ((PointedHomotopyRetract.wedgeMap fun f : Fin (s + 1) → Fin r ↦
        retract_cast_susp p₀ (Fin.sum_univ_succ fun q ↦ d (f q))).trans
      (.of_homeomorph (WedgeSum.equivHomeomorph (fun p : Σ _ : Fin s → Fin r, Fin r ↦ fam p.1 p.2)
          eFn)
        (WedgeSum.equivHomeomorph_base ..))).trans
      (.of_homeomorph_symm (WedgeSum.sigmaHomeomorph fam) (WedgeSum.sigmaHomeomorph_base fam))
    exact (hreidx.trans (.wedgeMap hsummand)).trans (hlhs.trans (hstep.trans hrhs))

/-- **Binomial wedge-smash splitting retract.**
If a compact Hausdorff pointed space `(P, p₀)` satisfies that `Σ^{d₁} P ∨ Σ^{d₂} P` (indexed over
`Fin 2`) is a pointed homotopy retract of `P^{\wedge (m + 1)}`, then for all `j k : ℕ`, the
`Nat.choose (j + k) j`-fold wedge of copies of `Σ^{j * d₁ + k * d₂} P` is a pointed homotopy
retract of `P^{\wedge ((j + k) * m + 1)}`. -/
theorem binomialSmashPowRetract {P : Type u} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    (p₀ : P) (d₁ d₂ m : ℕ)
    (hbase : PointedHomotopyRetract
      (WedgeSum (fun i : Fin 2 ↦
        IterReducedSuspension.basepoint p₀ (if i = 0 then d₁ else d₂)))
      (WedgeSum.base (fun i : Fin 2 ↦
        IterReducedSuspension.basepoint p₀ (if i = 0 then d₁ else d₂)))
      (SmashPow P p₀ (m + 1)) (SmashPow.basepoint p₀ (m + 1)))
    (j k : ℕ) :
    PointedHomotopyRetract
      (WedgeSum (fun _ : Fin ((j + k).choose j) ↦
        IterReducedSuspension.basepoint p₀ (j * d₁ + k * d₂)))
      (WedgeSum.base (fun _ : Fin ((j + k).choose j) ↦
        IterReducedSuspension.basepoint p₀ (j * d₁ + k * d₂)))
      (SmashPow P p₀ ((j + k) * m + 1)) (SmashPow.basepoint p₀ ((j + k) * m + 1)) := by
  let s := j + k
  let d : Fin 2 → ℕ := fun i ↦ if i = 0 then d₁ else d₂
  let S : Finset (Fin s → Fin 2) :=
    Finset.univ.filter fun f : Fin s → Fin 2 ↦ (Finset.univ.filter fun q ↦ f q = 0).card = j
  have hcard : Fintype.card S = s.choose j := by
    let eS : S ≃ Finset.powersetCard j (Finset.univ : Finset (Fin s)) :=
      { toFun := fun f ↦ ⟨Finset.univ.filter fun q ↦ f.1 q = 0,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp f.2).2⟩⟩
        invFun := fun A ↦ ⟨fun q ↦ if q ∈ A.1 then 0 else 1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by
            rw [show (Finset.univ.filter fun q : Fin s ↦
              (if q ∈ A.1 then (0 : Fin 2) else 1) = 0) = A.1 from by ext; simp]
            exact (Finset.mem_powersetCard.mp A.2).2⟩⟩
        left_inv := fun f ↦ Subtype.ext (funext fun q ↦ by
          change (if q ∈ Finset.univ.filter (fun q' ↦ f.1 q' = 0) then (0 : Fin 2) else 1) = f.1 q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h0 : f.1 q = 0
          · simp [h0]
          · have h1 : f.1 q = 1 := by omega
            simp [h1])
        right_inv := fun A ↦ Subtype.ext (by ext; simp) }
    rw [Fintype.card_congr eS, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  have hsum (f : S) : (∑ q : Fin s, d (f.1 q)) = j * d₁ + k * d₂ := by
    let A := Finset.univ.filter fun q : Fin s ↦ f.1 q = 0
    let B := Finset.univ.filter fun q : Fin s ↦ ¬ f.1 q = 0
    have hA : A.card = j := (Finset.mem_filter.mp f.2).2
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin s))) (p := fun q : Fin s ↦ f.1 q = 0)
    rw [Finset.card_univ, Fintype.card_fin] at htot
    have hB : B.card = k := by change A.card + B.card = j + k at htot; omega
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun q : Fin s ↦ f.1 q = 0) (f := fun q ↦ d (f.1 q)),
      Finset.sum_congr rfl (s₁ := A) (g := fun _ ↦ d₁) (fun q hq ↦ by
        simp [d, (Finset.mem_filter.mp hq).2]),
      Finset.sum_congr rfl (s₁ := B) (g := fun _ ↦ d₂) (fun q hq ↦ by
        simp [d, (Finset.mem_filter.mp hq).2]),
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hA, hB]
  let eFin : Fin (s.choose j) ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  let emb : Fin (s.choose j) ↪ (Fin s → Fin 2) :=
    eFin.toEmbedding.trans (Function.Embedding.subtype _)
  exact ((PointedHomotopyRetract.wedgeMap fun idx : Fin (s.choose j) ↦
      retract_cast_susp p₀ (hsum (eFin idx)).symm).trans
    (PointedHomotopyRetract.wedgeSubfamily
      (fun f : Fin s → Fin 2 ↦ IterReducedSuspension.basepoint p₀ (∑ q : Fin s, d (f q)))
      emb)).trans (iteratedShiftedWedgeSmashPowRetract p₀ d m hbase s)

/-- Corollary of `binomialSmashPowRetract` parameterized by total exponent `s` and `j ≤ s`: the
`s.choose j`-fold wedge of `Σ^{j * d₁ + (s - j) * d₂} P` is a pointed homotopy retract of
`P^{\wedge (s * m + 1)}`. -/
theorem binomialSmashPowRetract_of_le {P : Type u} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    (p₀ : P) (d₁ d₂ m : ℕ)
    (hbase : PointedHomotopyRetract
      (WedgeSum (fun i : Fin 2 ↦
        IterReducedSuspension.basepoint p₀ (if i = 0 then d₁ else d₂)))
      (WedgeSum.base (fun i : Fin 2 ↦
        IterReducedSuspension.basepoint p₀ (if i = 0 then d₁ else d₂)))
      (SmashPow P p₀ (m + 1)) (SmashPow.basepoint p₀ (m + 1)))
    {s j : ℕ} (hjs : j ≤ s) :
    PointedHomotopyRetract
      (WedgeSum (fun _ : Fin (s.choose j) ↦
        IterReducedSuspension.basepoint p₀ (j * d₁ + (s - j) * d₂)))
      (WedgeSum.base (fun _ : Fin (s.choose j) ↦
        IterReducedSuspension.basepoint p₀ (j * d₁ + (s - j) * d₂)))
      (SmashPow P p₀ (s * m + 1)) (SmashPow.basepoint p₀ (s * m + 1)) := by
  have h := binomialSmashPowRetract p₀ d₁ d₂ m hbase j (s - j)
  have hs : j + (s - j) = s := Nat.add_sub_cancel' hjs
  exact (PointedHomotopyRetract.wedgeMap fun _ : Fin (s.choose j) ↦
      retract_cast_susp p₀ rfl).trans
    (by
      have hidx : (j + (s - j)).choose j = s.choose j := by rw [hs]
      exact (PointedHomotopyRetract.of_homeomorph
        (WedgeSum.equivHomeomorph
          (fun _ : Fin ((j + (s - j)).choose j) ↦
            IterReducedSuspension.basepoint p₀ (j * d₁ + (s - j) * d₂))
          (finCongr hidx.symm))
        (WedgeSum.equivHomeomorph_base ..)).trans
        (h.trans (retract_cast_smashPow p₀ (by rw [hs]))))

/-- Homotopy abelian group retract corollary of `iteratedWedgeSmashPowRetract`: under the base
wedge-retract hypothesis on `(Y, y₀)`, `Fin (c ^ s) → homotopyAbGroup (Σ^{s * d} Y) _ n` is an
additive retract of `homotopyAbGroup (Σ^{s * a} (Y^{\wedge (s * m + 1)})) _ n`. -/
theorem iteratedWedgeSmashPowRetract_hasAddRetract {Y : Type u} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] (y₀ : Y) (a d c m : ℕ)
    (hbase : PointedHomotopyRetract
      (WedgeSum (fun _ : Fin c ↦ IterReducedSuspension.basepoint y₀ d))
      (WedgeSum.base (fun _ : Fin c ↦ IterReducedSuspension.basepoint y₀ d))
      (IterReducedSuspension (SmashPow Y y₀ (m + 1)) (SmashPow.basepoint y₀ (m + 1)) a)
      (IterReducedSuspension.basepoint (SmashPow.basepoint y₀ (m + 1)) a))
    (s n : ℕ) :
    AddCommGroup.HasAddRetract
      (Fin (c ^ s) → homotopyAbGroup (IterReducedSuspension Y y₀ (s * d))
        (IterReducedSuspension.basepoint y₀ (s * d)) n)
      (homotopyAbGroup
        (IterReducedSuspension (SmashPow Y y₀ (s * m + 1)) (SmashPow.basepoint y₀ (s * m + 1))
          (s * a))
        (IterReducedSuspension.basepoint (SmashPow.basepoint y₀ (s * m + 1)) (s * a)) n) :=
  (hasAddRetract_fin_homotopyAbGroup_wedge (IterReducedSuspension.basepoint y₀ (s * d))
    (c ^ s) n).trans
      ((iteratedWedgeSmashPowRetract y₀ a d c m hbase s).hasAddRetract_homotopyAbGroup n)

end TauCeti
