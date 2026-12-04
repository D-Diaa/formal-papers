module

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm

/-!
# Primary-Factor Induction and Splitting for Finite Abelian Groups

This module provides reusable structural induction and splitting principles for finite abelian
groups built on top of `AddCommGroup.exists_pi_zmod_prime_pow_pos_addEquiv`:

1. **Primary-factor separation (`AddCommGroup.exists_addEquiv_pi_zmod_two_prod`)**: every finite
   additive abelian group decomposes as `(Fin k → ZMod 2) × (∀ j : Fin r, ZMod (m j))`, where each
   remaining cyclic modulus `m j` is either an odd integer `> 1` or a power `2 ^ n` with `2 ≤ n`.
2. **Primary-factor induction**: additive and multiplicative induction principles (both standalone
   and with a fixed ambient direct factor `N`) reducing any isomorphism-invariant property of finite
   abelian groups (or `N × H`) to elementary abelian $2$-groups, odd-order cyclic extensions
   `ZMod m` (`Odd m`, `1 < m`), and $2$-power cyclic extensions `ZMod (2 ^ n)` (`2 ≤ n`).
3. **Even-order $2$-power splitting**: every finite abelian group of even order splits off a
   nontrivial cyclic $2$-power direct factor `ZMod (2 ^ l)` (`1 ≤ l`).
4. **Elementary abelian $2$-group characterization**: every finite group satisfying
   `∀ x : G, x ^ 2 = 1` is isomorphic to `Multiplicative (Fin k → ZMod 2)` for some `k : ℕ`.

## Main declarations

* `AddCommGroup.exists_addEquiv_pi_zmod_two_prod`: separates all `ZMod 2` factors from odd (`> 1`)
  and `2 ^ n` (`2 ≤ n`) cyclic factors.
* `AddCommGroup.induction_on_elementaryAbelianTwo_and_zmod`,
  `AddCommGroup.prod_induction_on_elementaryAbelianTwo_and_zmod`: additive primary-factor induction
  principles (standalone and with a fixed direct factor `N`).
* `CommGroup.induction_on_elementaryAbelianTwo_and_zmod`,
  `CommGroup.prod_induction_on_elementaryAbelianTwo_and_zmod`: multiplicative primary-factor
  induction principles (standalone and with a fixed direct factor `N`).
* `AddCommGroup.exists_addEquiv_zmod_two_pow_prod_of_even_card`,
  `CommGroup.exists_mulEquiv_zmod_two_pow_prod_of_even_card`,
  `CommGroup.exists_mulEquiv_zmod_two_pow_prod_of_even_natCard`: splitting off a nontrivial
  $2$-power cyclic factor from an even-order finite abelian group.
* `Group.exists_mulEquiv_elementaryAbelianTwo_of_sq_eq_one`: classification of finite groups of
  exponent dividing $2$.
* `AddCommGroup.exists_addEquiv_pi_zmod_two_prod_zmod_twelve`,
  `CommGroup.exists_mulEquiv_zmod_two_pow_prod_zmod_six`,
  `Group.exists_mulEquiv_elementaryAbelianTwo_klein`: concrete witnesses on nontrivial finite
  abelian groups.
-/

@[expose] public section

universe u

namespace AddCommGroup

section PrimaryInduction

private def piCongrEquiv {ι κ : Type*} (e : ι ≃ κ) {A : κ → Type*} [∀ j, AddCommGroup (A j)] :
    (∀ i, A (e i)) ≃+ (∀ j, A j) where
  toFun f j := cast (congrArg A (e.apply_symm_apply j)) (f (e.symm j))
  invFun g i := g (e i)
  left_inv f := funext fun i ↦ by
    dsimp only
    have he : e.symm (e i) = i := e.symm_apply_apply i
    exact eq_of_heq ((cast_heq _ _).trans (by rw [he]))
  right_inv g := funext fun j ↦ by
    dsimp only
    have he : e (e.symm j) = j := e.apply_symm_apply j
    exact eq_of_heq ((cast_heq _ _).trans (by rw [he]))
  map_add' f₁ f₂ := funext fun j ↦ by
    dsimp only [Pi.add_apply]
    generalize_proofs h
    have he : e (e.symm j) = j := e.apply_symm_apply j
    generalize e.symm j = i at h he ⊢
    cases he
    rfl

private def piSplitAddEquiv {ι : Type*} (p : ι → Prop) [DecidablePred p]
    (A : ι → Type*) [∀ i, AddCommGroup (A i)] :
    (∀ i, A i) ≃+ (∀ i : {i // p i}, A i.1) × (∀ i : {i // ¬ p i}, A i.1) where
  toFun f := (fun i ↦ f i.1, fun i ↦ f i.1)
  invFun g i := if h : p i then g.1 ⟨i, h⟩ else g.2 ⟨i, h⟩
  left_inv f := funext fun i ↦ by by_cases h : p i <;> simp [h]
  right_inv g := Prod.ext (funext fun ⟨i, h⟩ ↦ by simp [h]) (funext fun ⟨i, h⟩ ↦ by simp [h])
  map_add' _ _ := rfl

private def piFinSuccAddEquiv {r : ℕ} (A : Fin (r + 1) → Type*) [∀ i, AddCommGroup (A i)] :
    (∀ i : Fin (r + 1), A i) ≃+ (∀ i : Fin r, A i.castSucc) × A (Fin.last r) where
  toFun f := (fun i ↦ f i.castSucc, f (Fin.last r))
  invFun g i := Fin.lastCases g.2 (fun j ↦ g.1 j) i
  left_inv f := funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
  right_inv g := Prod.ext (funext fun j ↦ by simp) (by simp)
  map_add' _ _ := rfl

private def piFinZeroDropAddEquiv {G : Type*} [AddCommGroup G] (A : Fin 0 → Type*)
    [∀ i, AddCommGroup (A i)] : G ≃+ G × (∀ i : Fin 0, A i) where
  toFun x := (x, fun i ↦ Fin.elim0 i)
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (funext fun i ↦ Fin.elim0 i)
  map_add' _ _ := Prod.ext rfl (funext fun i ↦ Fin.elim0 i)

/-- Every finite additive abelian group `H` decomposes as an elementary abelian $2$-group
`Fin k → ZMod 2` times a finite product `∀ j : Fin r, ZMod (m j)` where each modulus `m j` is
either odd with `1 < m j` or a power `2 ^ n` with `2 ≤ n`. -/
theorem exists_addEquiv_pi_zmod_two_prod (H : Type*) [AddCommGroup H] [Finite H] :
    ∃ (k r : ℕ) (m : Fin r → ℕ),
      (∀ j, (Odd (m j) ∧ 1 < m j) ∨ ∃ n, 2 ≤ n ∧ m j = 2 ^ n) ∧
      Nonempty (H ≃+ (Fin k → ZMod 2) × (∀ j : Fin r, ZMod (m j))) := by
  classical
  obtain ⟨ι, p, e, hfin, hp, he, ⟨iso⟩⟩ := exists_pi_zmod_prime_pow_pos_addEquiv H
  let _ := Fintype.ofFinite ι
  let isTwo : ι → Prop := fun i ↦ p i ^ e i = 2
  let eSplit := piSplitAddEquiv isTwo (fun i ↦ ZMod (p i ^ e i))
  let e1 : {i // isTwo i} ≃ Fin (Fintype.card {i // isTwo i}) := Fintype.equivFin _
  let e2 : {i // ¬ isTwo i} ≃ Fin (Fintype.card {i // ¬ isTwo i}) := Fintype.equivFin _
  let isoLeft : (∀ i : {i // isTwo i}, ZMod (p i.1 ^ e i.1)) ≃+
      (Fin (Fintype.card {i // isTwo i}) → ZMod 2) :=
    (AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr i.2).toAddEquiv).trans
      (piCongrEquiv e1.symm).symm
  let m : Fin (Fintype.card {i // ¬ isTwo i}) → ℕ :=
    fun j ↦ p (e2.symm j).1 ^ e (e2.symm j).1
  let isoRight : (∀ i : {i // ¬ isTwo i}, ZMod (p i.1 ^ e i.1)) ≃+
      (∀ j : Fin (Fintype.card {i // ¬ isTwo i}), ZMod (m j)) :=
    (piCongrEquiv e2.symm).symm
  refine ⟨Fintype.card {i // isTwo i}, Fintype.card {i // ¬ isTwo i}, m, ?_,
    ⟨iso.trans (eSplit.trans (isoLeft.prodCongr isoRight))⟩⟩
  intro j
  let i := (e2.symm j).1
  have hpi : (p i).Prime := hp i
  have hei : 0 < e i := he i
  have hne2 : p i ^ e i ≠ 2 := (e2.symm j).2
  by_cases hp2 : p i = 2
  · right
    refine ⟨e i, ?_, by simp [m, i, hp2]⟩
    by_contra hlt
    have he1 : e i = 1 := by omega
    exact hne2 (by rw [hp2, he1, pow_one])
  · left
    exact ⟨(hpi.odd_of_ne_two hp2).pow, one_lt_pow₀ hpi.one_lt hei.ne'⟩

private def prodStepAddEquiv {N : Type u} [AddGroup N] {k r : ℕ} {m : Fin (r + 1) → ℕ} :
    (N × ULift.{u} ((Fin k → ZMod 2) × (∀ j : Fin r, ZMod (m j.castSucc)))) ×
      ULift.{u} (ZMod (m (Fin.last r))) ≃+
    N × ULift.{u} ((Fin k → ZMod 2) × (∀ j : Fin (r + 1), ZMod (m j))) where
  toFun x :=
    ⟨x.1.1, ⟨⟨x.1.2.down.1, (piFinSuccAddEquiv (fun j ↦ ZMod (m j))).symm
      (x.1.2.down.2, x.2.down)⟩⟩⟩
  invFun y :=
    let p := piFinSuccAddEquiv (fun j ↦ ZMod (m j)) y.2.down.2
    ⟨⟨y.1, ⟨⟨y.2.down.1, p.1⟩⟩⟩, ⟨p.2⟩⟩
  left_inv x := by rcases x with ⟨⟨_, ⟨⟨_, _⟩⟩⟩, ⟨_⟩⟩; simp only [AddEquiv.apply_symm_apply]
  right_inv y := by
    rcases y with ⟨_, ⟨⟨_, g⟩⟩⟩
    exact Prod.ext rfl (ULift.ext (Prod.ext rfl
      ((piFinSuccAddEquiv (fun j ↦ ZMod (m j))).symm_apply_apply g)))
  map_add' x y := by
    rcases x with ⟨⟨_, ⟨⟨_, g₁⟩⟩⟩, ⟨z₁⟩⟩; rcases y with ⟨⟨_, ⟨⟨_, g₂⟩⟩⟩, ⟨z₂⟩⟩
    exact Prod.ext rfl (ULift.ext (Prod.ext rfl
      (map_add (piFinSuccAddEquiv (fun j ↦ ZMod (m j))).symm (g₁, z₁) (g₂, z₂))))

private def uliftZModCongr {a b : ℕ} (h : a = b) : ULift.{u} (ZMod a) ≃+ ULift.{u} (ZMod b) :=
  (AddEquiv.ulift.trans (ZMod.ringEquivCongr h).toAddEquiv).trans AddEquiv.ulift.symm

private lemma neZero_of_odd_or_two_pow {m : ℕ}
    (h : (Odd m ∧ 1 < m) ∨ ∃ n, 2 ≤ n ∧ m = 2 ^ n) : NeZero m := by
  rcases h with ⟨_, hgt⟩ | ⟨n, _, rfl⟩
  · exact ⟨by omega⟩
  · infer_instance

/-- **Primary-factor induction with a fixed direct factor** for finite additive abelian groups:
if a property `P` of finite additive groups in `Type u` is invariant under `AddEquiv`, holds for
`N × ULift (Fin k → ZMod 2)`, and is preserved by direct products with `ULift (ZMod m)`
(`Odd m`, `1 < m`) and `ULift (ZMod (2 ^ n))` (`2 ≤ n`), then `P (N × H)` holds for every finite
additive abelian group `H : Type u`. -/
theorem prod_induction_on_elementaryAbelianTwo_and_zmod
    (N : Type u) [AddGroup N] [Fintype N]
    (P : ∀ (G : Type u) [AddGroup G] [Fintype G], Prop)
    (h_congr : ∀ {G₁ G₂ : Type u} [AddGroup G₁] [Fintype G₁] [AddGroup G₂] [Fintype G₂],
      (G₁ ≃+ G₂) → P G₁ → P G₂)
    (h_base : ∀ k : ℕ, P (N × ULift.{u} (Fin k → ZMod 2)))
    (h_odd : ∀ (G : Type u) [AddGroup G] [Fintype G] (m : ℕ) [NeZero m],
      Odd m → 1 < m → P G → P (G × ULift.{u} (ZMod m)))
    (h_two : ∀ (G : Type u) [AddGroup G] [Fintype G] (n : ℕ),
      2 ≤ n → P G → P (G × ULift.{u} (ZMod (2 ^ n))))
    (H : Type u) [AddCommGroup H] [Fintype H] : P (N × H) := by
  obtain ⟨k, r, m, hm, ⟨eH⟩⟩ := exists_addEquiv_pi_zmod_two_prod H
  have hstep : ∀ (r : ℕ) (m : Fin r → ℕ),
      (∀ j, (Odd (m j) ∧ 1 < m j) ∨ ∃ n, 2 ≤ n ∧ m j = 2 ^ n) →
      ∀ [∀ j, NeZero (m j)],
      P (N × ULift.{u} ((Fin k → ZMod 2) × (∀ j : Fin r, ZMod (m j)))) := by
    intro r
    induction r with
    | zero =>
      intro m _ _
      exact h_congr ((AddEquiv.refl N).prodCongr
        ((AddEquiv.ulift.trans (piFinZeroDropAddEquiv _)).trans AddEquiv.ulift.symm)) (h_base k)
    | succ r ih =>
      intro m hm _
      have hprev := ih (fun j ↦ m j.castSucc) (fun j ↦ hm j.castSucc)
      rcases hm (Fin.last r) with ⟨hodd, hgt⟩ | ⟨n, hn, heq⟩
      · exact h_congr (prodStepAddEquiv (m := m)) (h_odd _ (m (Fin.last r)) hodd hgt hprev)
      · exact h_congr (((AddEquiv.refl _).prodCongr (uliftZModCongr heq.symm)).trans
          (prodStepAddEquiv (m := m))) (h_two _ n hn hprev)
  have _ : ∀ j, NeZero (m j) := fun j ↦ neZero_of_odd_or_two_pow (hm j)
  exact h_congr ((AddEquiv.refl N).prodCongr (AddEquiv.ulift.trans eH.symm)) (hstep r m hm)

/-- **Primary-factor induction** for finite additive abelian groups: any isomorphism-invariant
property holding for elementary abelian $2$-groups and closed under direct products with `ZMod m`
(`Odd m`, `1 < m`) and `ZMod (2 ^ n)` (`2 ≤ n`) holds for all finite additive abelian groups. -/
theorem induction_on_elementaryAbelianTwo_and_zmod
    (P : ∀ (G : Type u) [AddCommGroup G] [Fintype G], Prop)
    (h_congr : ∀ {G₁ G₂ : Type u} [AddCommGroup G₁] [Fintype G₁] [AddCommGroup G₂] [Fintype G₂],
      (G₁ ≃+ G₂) → P G₁ → P G₂)
    (h_base : ∀ k : ℕ, P (ULift.{u} (Fin k → ZMod 2)))
    (h_odd : ∀ (G : Type u) [AddCommGroup G] [Fintype G] (m : ℕ) [NeZero m],
      Odd m → 1 < m → P G → P (G × ULift.{u} (ZMod m)))
    (h_two : ∀ (G : Type u) [AddCommGroup G] [Fintype G] (n : ℕ),
      2 ≤ n → P G → P (G × ULift.{u} (ZMod (2 ^ n))))
    (H : Type u) [AddCommGroup H] [Fintype H] : P H := by
  obtain ⟨k, r, m, hm, ⟨eH⟩⟩ := exists_addEquiv_pi_zmod_two_prod H
  have hstep : ∀ (r : ℕ) (m : Fin r → ℕ),
      (∀ j, (Odd (m j) ∧ 1 < m j) ∨ ∃ n, 2 ≤ n ∧ m j = 2 ^ n) →
      ∀ [∀ j, NeZero (m j)],
      P (ULift.{u} ((Fin k → ZMod 2) × (∀ j : Fin r, ZMod (m j)))) := by
    intro r
    induction r with
    | zero =>
      intro m _ _
      exact h_congr ((AddEquiv.ulift.trans (piFinZeroDropAddEquiv _)).trans AddEquiv.ulift.symm)
        (h_base k)
    | succ r ih =>
      intro m hm _
      have hprev := ih (fun j ↦ m j.castSucc) (fun j ↦ hm j.castSucc)
      let eStep :
          ULift.{u} ((Fin k → ZMod 2) × (∀ j : Fin r, ZMod (m j.castSucc))) ×
            ULift.{u} (ZMod (m (Fin.last r))) ≃+
          ULift.{u} ((Fin k → ZMod 2) × (∀ j : Fin (r + 1), ZMod (m j))) :=
        { toFun := fun ⟨⟨⟨f, g⟩⟩, ⟨z⟩⟩ ↦
            ⟨⟨f, (piFinSuccAddEquiv (fun j ↦ ZMod (m j))).symm (g, z)⟩⟩
          invFun := fun ⟨⟨f, g⟩⟩ ↦
            let p := piFinSuccAddEquiv (fun j ↦ ZMod (m j)) g
            ⟨⟨⟨f, p.1⟩⟩, ⟨p.2⟩⟩
          left_inv := fun ⟨⟨⟨_, _⟩⟩, ⟨_⟩⟩ ↦ by simp only [AddEquiv.apply_symm_apply]
          right_inv := fun ⟨⟨_, g⟩⟩ ↦ ULift.ext (Prod.ext rfl
            ((piFinSuccAddEquiv (fun j ↦ ZMod (m j))).symm_apply_apply g))
          map_add' := fun ⟨⟨⟨_, g₁⟩⟩, ⟨z₁⟩⟩ ⟨⟨⟨_, g₂⟩⟩, ⟨z₂⟩⟩ ↦ ULift.ext (Prod.ext rfl
            (map_add (piFinSuccAddEquiv (fun j ↦ ZMod (m j))).symm (g₁, z₁) (g₂, z₂))) }
      rcases hm (Fin.last r) with ⟨hodd, hgt⟩ | ⟨n, hn, heq⟩
      · exact h_congr eStep (h_odd _ (m (Fin.last r)) hodd hgt hprev)
      · exact h_congr (((AddEquiv.refl _).prodCongr (uliftZModCongr heq.symm)).trans eStep)
          (h_two _ n hn hprev)
  have _ : ∀ j, NeZero (m j) := fun j ↦ neZero_of_odd_or_two_pow (hm j)
  exact h_congr (AddEquiv.ulift.trans eH.symm) (hstep r m hm)

private lemma exists_dvd_of_prime_dvd_prod {ι : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℕ) (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at h
    exact absurd (Nat.dvd_one.mp h) hp.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hdi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hdi⟩

/-- Every finite additive abelian group `H : Type u` of even order splits off a nontrivial cyclic
$2$-power direct factor: `H ≃+ ZMod (2 ^ l) × K` with `1 ≤ l` and `K : Type u`. -/
theorem exists_addEquiv_zmod_two_pow_prod_of_even_card
    (H : Type u) [AddCommGroup H] [Fintype H] (hcard : Even (Fintype.card H)) :
    ∃ (l : ℕ) (K : Type u) (_ : AddCommGroup K) (_ : Fintype K),
      1 ≤ l ∧ Nonempty (H ≃+ ZMod (2 ^ l) × K) := by
  classical
  obtain ⟨ι, p, e, hfin, hp, he, ⟨iso⟩⟩ := exists_pi_zmod_prime_pow_pos_addEquiv H
  let _ := Fintype.ofFinite ι
  have hnz : ∀ i, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  have hcard_eq : Fintype.card H = ∏ i : ι, p i ^ e i := by
    rw [Fintype.card_congr iso.toEquiv, Fintype.card_pi]
    simp [ZMod.card]
  have h2dvd : 2 ∣ ∏ i : ι, p i ^ e i := by
    rw [← hcard_eq]
    exact even_iff_two_dvd.mp hcard
  obtain ⟨i₀, _, hi₀⟩ := exists_dvd_of_prime_dvd_prod Nat.prime_two Finset.univ _ h2dvd
  have hp_eq : p i₀ = 2 := by
    have h2dvd_p : 2 ∣ p i₀ := Nat.prime_two.dvd_of_dvd_pow hi₀
    exact ((Nat.dvd_prime (hp i₀)).mp h2dvd_p).resolve_left (by norm_num) |>.symm
  have hpow_eq : p i₀ ^ e i₀ = 2 ^ e i₀ := by rw [hp_eq]
  let eMod : ZMod (p i₀ ^ e i₀) ≃+ ZMod (2 ^ e i₀) := (ZMod.ringEquivCongr hpow_eq).toAddEquiv
  let eHead : (∀ i : {i // i = i₀}, ZMod (p i.1 ^ e i.1)) ≃+ ZMod (2 ^ e i₀) :=
    { toFun := fun f ↦ eMod (f ⟨i₀, rfl⟩)
      invFun := fun x ⟨i, hi⟩ ↦ by subst hi; exact eMod.symm x
      left_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by subst hi; exact eMod.symm_apply_apply _
      right_inv := fun x ↦ eMod.apply_symm_apply x
      map_add' := fun _ _ ↦ map_add eMod _ _ }
  let K : Type u := ULift.{u} (∀ i : {i // i ≠ i₀}, ZMod (p i.1 ^ e i.1))
  let eSplit : (∀ i, ZMod (p i ^ e i)) ≃+ ZMod (2 ^ e i₀) × K :=
    (piSplitAddEquiv (fun i ↦ i = i₀) (fun i ↦ ZMod (p i ^ e i))).trans
      (eHead.prodCongr AddEquiv.ulift.symm)
  exact ⟨e i₀, K, inferInstance, inferInstance, he i₀, ⟨iso.trans eSplit⟩⟩

end PrimaryInduction

end AddCommGroup

namespace CommGroup

section PrimaryInduction

private def uliftMulEquiv (A : Type) [AddGroup A] :
    ULift.{u} (Multiplicative A) ≃* Multiplicative (ULift.{u} A) :=
  MulEquiv.ulift.trans (AddEquiv.toMultiplicative AddEquiv.ulift.symm)

private def prodUliftMulEquiv (G : Type u) [AddGroup G] (A : Type) [AddGroup A] :
    Multiplicative G × ULift.{u} (Multiplicative A) ≃* Multiplicative (G × ULift.{u} A) :=
  ((MulEquiv.refl _).prodCongr (uliftMulEquiv A)).trans (MulEquiv.prodMultiplicative _ _).symm

/-- **Primary-factor induction with a fixed direct factor** for finite multiplicative abelian
groups: given a finite group `N : Type u` and an isomorphism-invariant property `P` of finite
groups in `Type u`, if `P` holds for `N × ULift (Multiplicative (Fin k → ZMod 2))` and is
preserved by direct products with `ULift (Multiplicative (ZMod m))` (`Odd m`, `1 < m`) and
`ULift (Multiplicative (ZMod (2 ^ n)))` (`2 ≤ n`), then `P (N × H)` holds for every finite
commutative group `H : Type u`. -/
theorem prod_induction_on_elementaryAbelianTwo_and_zmod
    (N : Type u) [Group N] [Fintype N]
    (P : ∀ (G : Type u) [Group G] [Fintype G], Prop)
    (h_congr : ∀ {G₁ G₂ : Type u} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂],
      (G₁ ≃* G₂) → P G₁ → P G₂)
    (h_base : ∀ k : ℕ, P (N × ULift.{u} (Multiplicative (Fin k → ZMod 2))))
    (h_odd : ∀ (G : Type u) [Group G] [Fintype G] (m : ℕ) [NeZero m],
      Odd m → 1 < m → P G → P (G × ULift.{u} (Multiplicative (ZMod m))))
    (h_two : ∀ (G : Type u) [Group G] [Fintype G] (n : ℕ),
      2 ≤ n → P G → P (G × ULift.{u} (Multiplicative (ZMod (2 ^ n)))))
    (H : Type u) [CommGroup H] [Fintype H] : P (N × H) := by
  let Q : ∀ (G : Type u) [AddGroup G] [Fintype G], Prop := fun G _ _ ↦ P (Multiplicative G)
  have hQ : Q (Additive N × Additive H) :=
    AddCommGroup.prod_induction_on_elementaryAbelianTwo_and_zmod (Additive N) Q
      (fun e h1 ↦ h_congr (AddEquiv.toMultiplicative e) h1)
      (fun k ↦ h_congr
        (((MulEquiv.multiplicativeAdditive (H := N)).symm.prodCongr
          (uliftMulEquiv (Fin k → ZMod 2))).trans (MulEquiv.prodMultiplicative _ _).symm)
        (h_base k))
      (fun G _ _ m _ hodd hgt hG ↦
        h_congr (prodUliftMulEquiv G (ZMod m)) (h_odd (Multiplicative G) m hodd hgt hG))
      (fun G _ _ n hn hG ↦
        h_congr (prodUliftMulEquiv G (ZMod (2 ^ n))) (h_two (Multiplicative G) n hn hG))
      (Additive H)
  exact h_congr
    ((MulEquiv.prodMultiplicative (Additive N) (Additive H)).trans
      ((MulEquiv.multiplicativeAdditive (H := N)).prodCongr
        (MulEquiv.multiplicativeAdditive (H := H))))
    hQ

/-- **Primary-factor induction** for finite multiplicative abelian groups: any
isomorphism-invariant property holding for elementary abelian $2$-groups and closed under direct
products with `Multiplicative (ZMod m)` (`Odd m`, `1 < m`) and `Multiplicative (ZMod (2 ^ n))`
(`2 ≤ n`) holds for all finite commutative groups. -/
theorem induction_on_elementaryAbelianTwo_and_zmod
    (P : ∀ (G : Type u) [CommGroup G] [Fintype G], Prop)
    (h_congr : ∀ {G₁ G₂ : Type u} [CommGroup G₁] [Fintype G₁] [CommGroup G₂] [Fintype G₂],
      (G₁ ≃* G₂) → P G₁ → P G₂)
    (h_base : ∀ k : ℕ, P (ULift.{u} (Multiplicative (Fin k → ZMod 2))))
    (h_odd : ∀ (G : Type u) [CommGroup G] [Fintype G] (m : ℕ) [NeZero m],
      Odd m → 1 < m → P G → P (G × ULift.{u} (Multiplicative (ZMod m))))
    (h_two : ∀ (G : Type u) [CommGroup G] [Fintype G] (n : ℕ),
      2 ≤ n → P G → P (G × ULift.{u} (Multiplicative (ZMod (2 ^ n)))))
    (H : Type u) [CommGroup H] [Fintype H] : P H := by
  let Q : ∀ (G : Type u) [AddCommGroup G] [Fintype G], Prop := fun G _ _ ↦ P (Multiplicative G)
  have hQ : Q (Additive H) :=
    AddCommGroup.induction_on_elementaryAbelianTwo_and_zmod Q
      (fun e h1 ↦ h_congr (AddEquiv.toMultiplicative e) h1)
      (fun k ↦ h_congr (uliftMulEquiv (Fin k → ZMod 2)) (h_base k))
      (fun G _ _ m _ hodd hgt hG ↦
        h_congr (prodUliftMulEquiv G (ZMod m)) (h_odd (Multiplicative G) m hodd hgt hG))
      (fun G _ _ n hn hG ↦
        h_congr (prodUliftMulEquiv G (ZMod (2 ^ n))) (h_two (Multiplicative G) n hn hG))
      (Additive H)
  exact h_congr (MulEquiv.multiplicativeAdditive (H := H)) hQ

/-- Every finite multiplicative abelian group `H : Type u` of even order splits off a nontrivial
cyclic $2$-power direct factor: `H ≃* Multiplicative (ZMod (2 ^ l)) × K` with `1 ≤ l` and
`K : Type u`. -/
theorem exists_mulEquiv_zmod_two_pow_prod_of_even_card
    (H : Type u) [CommGroup H] [Fintype H] (hcard : Even (Fintype.card H)) :
    ∃ (l : ℕ) (K : Type u) (_ : CommGroup K) (_ : Fintype K),
      1 ≤ l ∧ Nonempty (H ≃* Multiplicative (ZMod (2 ^ l)) × K) := by
  have hcard' : Even (Fintype.card (Additive H)) := by
    simpa [Fintype.card_congr (Additive.toMul (α := H))] using hcard
  obtain ⟨l, K, _, _, hl, ⟨e⟩⟩ :=
    AddCommGroup.exists_addEquiv_zmod_two_pow_prod_of_even_card (Additive H) hcard'
  refine ⟨l, Multiplicative K, inferInstance, inferInstance, hl, ⟨?_⟩⟩
  exact (MulEquiv.multiplicativeAdditive (H := H)).symm.trans
    ((AddEquiv.toMultiplicative e).trans (MulEquiv.prodMultiplicative (ZMod (2 ^ l)) K))

/-- Every finite commutative group `H` of even `Nat.card H` splits as
`Multiplicative (ZMod (2 ^ l)) × K` for some `1 ≤ l` and finite commutative group `K : Type u`. -/
theorem exists_mulEquiv_zmod_two_pow_prod_of_even_natCard
    (H : Type u) [CommGroup H] [Finite H] (hcard : Even (Nat.card H)) :
    ∃ (l : ℕ) (K : Type u) (_ : CommGroup K) (_ : Finite K),
      1 ≤ l ∧ Nonempty (H ≃* Multiplicative (ZMod (2 ^ l)) × K) := by
  cases nonempty_fintype H
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨l, K, _, _, hl, he⟩ := exists_mulEquiv_zmod_two_pow_prod_of_even_card H hcard
  exact ⟨l, K, inferInstance, inferInstance, hl, he⟩

end PrimaryInduction

end CommGroup

namespace Group

/-- Every finite group `G` in which every element satisfies `x ^ 2 = 1` is isomorphic to an
elementary abelian $2$-group `Multiplicative (Fin k → ZMod 2)` for some `k : ℕ`. -/
theorem exists_mulEquiv_elementaryAbelianTwo_of_sq_eq_one
    (G : Type*) [Group G] [Finite G] (hsq : ∀ x : G, x ^ 2 = 1) :
    ∃ k : ℕ, Nonempty (G ≃* Multiplicative (Fin k → ZMod 2)) := by
  have hinv : ∀ x : G, x⁻¹ = x := fun x ↦
    inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq x)
  have hcomm : ∀ x y : G, x * y = y * x := fun x y ↦ by
    calc
      x * y = (x * y)⁻¹ := (hinv (x * y)).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
      _ = y * x := by rw [hinv y, hinv x]
  let _ : CommGroup G := { ‹Group G› with mul_comm := hcomm }
  obtain ⟨k, r, m, hm, ⟨e⟩⟩ := AddCommGroup.exists_addEquiv_pi_zmod_two_prod (Additive G)
  have hr0 : r = 0 := by
    by_contra hr
    let j₀ : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
    have h2smul : ∀ x : Additive G, x + x = 0 := fun x ↦
      Additive.toMul.injective (by simpa [sq] using hsq (Additive.toMul x))
    have h2_target : ∀ y : (Fin k → ZMod 2) × (∀ j : Fin r, ZMod (m j)), y + y = 0 := fun y ↦ by
      rw [← e.apply_symm_apply y, ← map_add, h2smul, map_zero]
    let y : (Fin k → ZMod 2) × (∀ j : Fin r, ZMod (m j)) :=
      (0, fun j ↦ if j = j₀ then (1 : ZMod (m j)) else 0)
    have hy : (1 : ZMod (m j₀)) + (1 : ZMod (m j₀)) = 0 := by
      simpa [y] using congrFun (congrArg Prod.snd (h2_target y)) j₀
    have hy2 : ((2 : ℕ) : ZMod (m j₀)) = 0 := by
      simpa [Nat.cast_ofNat, one_add_one_eq_two] using hy
    have hmdvd : m j₀ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (m j₀)).mp hy2
    rcases hm j₀ with ⟨hodd, hgt⟩ | ⟨n, hn, heq⟩
    · have hle : m j₀ ≤ 2 := Nat.le_of_dvd (by norm_num) hmdvd
      have hm2 : m j₀ = 2 := by omega
      rw [hm2] at hodd
      exact (Nat.not_odd_iff_even.mpr (by decide : Even 2)) hodd
    · rw [heq] at hmdvd
      have hle : 2 ^ n ≤ 2 := Nat.le_of_dvd (by norm_num) hmdvd
      have h4 : 4 ≤ 2 ^ n :=
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      omega
  subst hr0
  let eDrop : (Fin k → ZMod 2) × (∀ j : Fin 0, ZMod (m j)) ≃+ (Fin k → ZMod 2) :=
    { toFun := fun x ↦ x.1
      invFun := fun f ↦ (f, fun j ↦ Fin.elim0 j)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun j ↦ Fin.elim0 j)
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact ⟨k, ⟨(MulEquiv.multiplicativeAdditive (H := G)).symm.trans
    (AddEquiv.toMultiplicative (e.trans eDrop))⟩⟩

end Group

section Witnesses

/-- Concrete witness for `AddCommGroup.exists_addEquiv_pi_zmod_two_prod` on `ZMod 12`. -/
theorem AddCommGroup.exists_addEquiv_pi_zmod_two_prod_zmod_twelve :
    ∃ (k r : ℕ) (m : Fin r → ℕ),
      (∀ j, (Odd (m j) ∧ 1 < m j) ∨ ∃ n, 2 ≤ n ∧ m j = 2 ^ n) ∧
      Nonempty (ZMod 12 ≃+ (Fin k → ZMod 2) × (∀ j : Fin r, ZMod (m j))) :=
  AddCommGroup.exists_addEquiv_pi_zmod_two_prod (ZMod 12)

/-- Concrete witness for `CommGroup.exists_mulEquiv_zmod_two_pow_prod_of_even_card` on
`Multiplicative (ZMod 6)`. -/
theorem CommGroup.exists_mulEquiv_zmod_two_pow_prod_zmod_six :
    ∃ (l : ℕ) (K : Type) (_ : CommGroup K) (_ : Fintype K),
      1 ≤ l ∧ Nonempty (Multiplicative (ZMod 6) ≃* Multiplicative (ZMod (2 ^ l)) × K) :=
  CommGroup.exists_mulEquiv_zmod_two_pow_prod_of_even_card (Multiplicative (ZMod 6))
    ⟨3, by decide⟩

/-- Concrete witness for `Group.exists_mulEquiv_elementaryAbelianTwo_of_sq_eq_one` on the Klein
four-group `Multiplicative (ZMod 2 × ZMod 2)`. -/
theorem Group.exists_mulEquiv_elementaryAbelianTwo_klein :
    ∃ k : ℕ,
      Nonempty (Multiplicative (ZMod 2 × ZMod 2) ≃* Multiplicative (Fin k → ZMod 2)) :=
  Group.exists_mulEquiv_elementaryAbelianTwo_of_sq_eq_one (Multiplicative (ZMod 2 × ZMod 2))
    (by decide)

end Witnesses
