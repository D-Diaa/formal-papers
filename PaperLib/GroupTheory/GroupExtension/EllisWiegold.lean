module

public import PaperLib.GroupTheory.Commutator.GradedLie
public import PaperLib.GroupTheory.GroupExtension.GaneaSequence
public import PaperLib.GroupTheory.GroupExtension.IteratedJacobi
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

import TauCeti.Algebra.GroupAction.Trivial
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Ellis–Wiegold Commutator Map and Nilpotent Schur Multiplier Bound

Building on `PaperLib.GroupTheory.GroupExtension.IteratedJacobi`, this module constructs
the Ellis–Wiegold commutator map
$\varepsilon_k \colon \bigotimes_{j=0}^{k+1} (G / Z(G))^{\mathrm{ab}} \to
(\gamma_k(G) / \gamma_{k+1}(G)) \otimes_{\mathbb{Z}} (G / Z(G))^{\mathrm{ab}}$
on the $0$-indexed lower central series ($\gamma_0(G) = G$, $\gamma_1(G) = [G, G]$,
$\gamma_{k+1}(G) = [\gamma_k(G), G]$), proves that Ganea's pairing on
$(G / \gamma_{k+1}(G), \gamma_k(G) / \gamma_{k+1}(G))$ descends to
$(\gamma_k(G) / \gamma_{k+1}(G)) \otimes_{\mathbb{Z}} (G / Z(G))^{\mathrm{ab}}$ and annihilates
$\mathrm{im}(\varepsilon_k)$, and deduces the Ellis–Wiegold Schur multiplier inequality for finite
nilpotent groups together with concrete nontriviality and sharpness witnesses.

## Main declarations

* `Group.QbarAb`, `Group.LCFactor`, `Group.leftIterComm`, `Group.rightIterComm`,
  `Group.ellisWiegoldLeftComm`, `Group.ellisWiegoldMap`, `Group.ellisWiegoldMap_tprod`,
  `Group.ellisWiegoldMap_one_tprod`, `Group.ellisWiegoldMapTwo`, `Group.ellisWiegoldMapTwo_tmul`,
  `Group.range_ellisWiegoldMapTwo_eq`.
* `Group.lcFactorSubgroup`, `Group.lcFactorEquiv`, `Group.ellisWiegoldGaneaMap`,
  `Group.range_ellisWiegoldGaneaMap_eq`,
  `Group.ellisWiegoldGaneaMap_comp_ellisWiegoldMap_eq_zero`.
* `Group.natCard_schurMultiplier_mul_card_commutator_mul_prod_le`,
  `Group.natCard_schurMultiplier_mul_card_commutator_mul_range_le_of_nilpotencyClass_eq_two`,
  `Group.natCard_schurMultiplier_eq_abelianization_of_nilpotencyClass_le_one`.
-/

public section

open Subgroup PaperLib.Subgroup
open scoped commutatorElement TensorProduct

/-! ## 1. Ellis–Wiegold Commutator Map -/

namespace Group
section EllisWiegoldMap

/-- Additive abelianization `(G ⧸ Z(G))^{ab}` of the central quotient of `G`. -/
abbrev QbarAb (G : Type*) [Group G] : Type _ :=
  Additive (Group.Abelianization (G ⧸ Subgroup.center G))

/-- The `k`-th lower central factor `(γ_k(G) ⧸ γ_{k+1}(G))_{add}` for the `0`-indexed lower
central series of `G`. -/
abbrev LCFactor (G : Type*) [Group G] (k : ℕ) : Type _ :=
  (isStronglyCentralFiltration_lowerCentralSeries (G := G)).GradedPiece k

/-- Left-nested iterated group commutator `⁅...⁅x 0, x 1⁆, ..., x n⁆`. -/
def leftIterComm {G : Type*} [Group G] : ∀ {n : ℕ}, (Fin (n + 1) → G) → G
  | 0, x => x 0
  | _ + 1, x => ⁅leftIterComm (x ∘ Fin.castSucc), x (Fin.last _)⁆

/-- Right-nested iterated group commutator `⁅x 0, ⁅x 1, ..., x n⁆...⁆`. -/
def rightIterComm {G : Type*} [Group G] : ∀ {n : ℕ}, (Fin (n + 1) → G) → G
  | 0, x => x 0
  | _ + 1, x => ⁅x 0, rightIterComm (x ∘ Fin.succ)⁆

@[simp, grind =]
theorem leftIterComm_zero {G : Type*} [Group G] (x : Fin 1 → G) : leftIterComm x = x 0 := by rfl

@[simp, grind =]
theorem leftIterComm_succ {G : Type*} [Group G] {n : ℕ} (x : Fin (n + 2) → G) :
    leftIterComm x = ⁅leftIterComm (x ∘ Fin.castSucc), x (Fin.last (n + 1))⁆ := by rfl

@[simp, grind =]
theorem rightIterComm_zero {G : Type*} [Group G] (x : Fin 1 → G) : rightIterComm x = x 0 := by rfl

@[simp, grind =]
theorem rightIterComm_succ {G : Type*} [Group G] {n : ℕ} (x : Fin (n + 2) → G) :
    rightIterComm x = ⁅x 0, rightIterComm (x ∘ Fin.succ)⁆ := by rfl

/-- Any left-nested iterated commutator of `n + 1` elements lies in `γ_n(G)`. -/
theorem leftIterComm_mem_lowerCentralSeries {G : Type*} [Group G] :
    ∀ {n : ℕ} (x : Fin (n + 1) → G),
      leftIterComm x ∈ (⊤ : Subgroup G).lowerCentralSeries n
  | 0, _ => by simp
  | _ + 1, x => by
    rw [leftIterComm_succ, lowerCentralSeries_succ]
    exact commutator_mem_commutator (leftIterComm_mem_lowerCentralSeries (x ∘ Fin.castSucc))
      (mem_top _)

/-- Any right-nested iterated commutator of `n + 1` elements lies in `γ_n(G)`. -/
theorem rightIterComm_mem_lowerCentralSeries {G : Type*} [Group G] :
    ∀ {n : ℕ} (x : Fin (n + 1) → G),
      rightIterComm x ∈ (⊤ : Subgroup G).lowerCentralSeries n
  | 0, _ => by simp
  | _ + 1, x => by
    rw [rightIterComm_succ, lowerCentralSeries_succ, commutator_comm]
    exact commutator_mem_commutator (mem_top _) (rightIterComm_mem_lowerCentralSeries _)

/-- Group homomorphisms commute with `Group.leftIterComm`. -/
theorem map_leftIterComm {G H : Type*} [Group G] [Group H] (φ : G →* H) :
    ∀ {n : ℕ} (x : Fin (n + 1) → G), φ (leftIterComm x) = leftIterComm (φ ∘ x)
  | 0, _ => rfl
  | _ + 1, x => by
    simp only [leftIterComm_succ, map_commutatorElement, Function.comp_apply]
    rw [map_leftIterComm φ (x ∘ Fin.castSucc)]; rfl

/-- Group homomorphisms commute with `Group.rightIterComm`. -/
theorem map_rightIterComm {G H : Type*} [Group G] [Group H] (φ : G →* H) :
    ∀ {n : ℕ} (x : Fin (n + 1) → G), φ (rightIterComm x) = rightIterComm (φ ∘ x)
  | 0, _ => rfl
  | _ + 1, x => by
    simp only [rightIterComm_succ, map_commutatorElement, Function.comp_apply]
    rw [map_rightIterComm φ (x ∘ Fin.succ)]; rfl

/-- Left-hand group commutator factor corresponding to `LieRing.ellisWiegoldLeftBracket`. -/
def ellisWiegoldLeftComm {G : Type*} [Group G] {n : ℕ} (_hn : 1 ≤ n)
    (x : Fin (n + 1) → G) (j : Fin (n + 1)) : G :=
  if _h0 : j.1 = 0 then rightIterComm (n := n - 1) (fun i ↦ x ⟨i.1 + 1, by omega⟩)
  else if _htop : j.1 = n then leftIterComm (n := n - 1) (fun i ↦ x ⟨i.1, by omega⟩)
  else ⁅rightIterComm (n := n - j.1 - 1) (fun i ↦ x ⟨j.1 + 1 + i.1, by omega⟩),
    leftIterComm (n := j.1 - 1) (fun i ↦ x ⟨i.1, by omega⟩)⁆

/-- Defining expression for `Group.ellisWiegoldLeftComm`. -/
theorem ellisWiegoldLeftComm_def {G : Type*} [Group G] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → G) (j : Fin (n + 1)) :
    ellisWiegoldLeftComm hn x j =
      if _h0 : j.1 = 0 then rightIterComm (n := n - 1) (fun i ↦ x ⟨i.1 + 1, by omega⟩)
      else if _htop : j.1 = n then leftIterComm (n := n - 1) (fun i ↦ x ⟨i.1, by omega⟩)
      else ⁅rightIterComm (n := n - j.1 - 1) (fun i ↦ x ⟨j.1 + 1 + i.1, by omega⟩),
        leftIterComm (n := j.1 - 1) (fun i ↦ x ⟨i.1, by omega⟩)⁆ := by rfl

/-- `Group.ellisWiegoldLeftComm` lies in `γ_{n - 1}(G)`. -/
theorem ellisWiegoldLeftComm_mem_lowerCentralSeries {G : Type*} [Group G] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → G) (j : Fin (n + 1)) :
    ellisWiegoldLeftComm hn x j ∈ (⊤ : Subgroup G).lowerCentralSeries (n - 1) := by
  rw [ellisWiegoldLeftComm_def]
  split_ifs with h0 htop
  · exact rightIterComm_mem_lowerCentralSeries _
  · exact leftIterComm_mem_lowerCentralSeries _
  · have hidx : (n - j.1 - 1) + (j.1 - 1) + 1 = n - 1 := by omega
    exact hidx ▸ commutator_top_lowerCentralSeries_le G (n - j.1 - 1) (j.1 - 1)
      (commutator_mem_commutator (rightIterComm_mem_lowerCentralSeries _)
        (leftIterComm_mem_lowerCentralSeries _))

/-- Group homomorphisms commute with `Group.ellisWiegoldLeftComm`. -/
theorem map_ellisWiegoldLeftComm {G H : Type*} [Group G] [Group H] (φ : G →* H)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + 1) → G) (j : Fin (n + 1)) :
    φ (ellisWiegoldLeftComm hn x j) = ellisWiegoldLeftComm hn (φ ∘ x) j := by
  rw [ellisWiegoldLeftComm_def, ellisWiegoldLeftComm_def]
  split_ifs
  · exact map_rightIterComm φ _
  · exact map_leftIterComm φ _
  · rw [map_commutatorElement, map_rightIterComm φ _, map_leftIterComm φ _]; rfl

private lemma lowerCentralLieOf_congr {G : Type*} [Group G] {a b : ℕ} (hab : a = b)
    (v : LCFactor G a) :
    lowerCentralLieOf G a v = lowerCentralLieOf G b
      ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedPieceCongr hab v) := by
  subst hab; simp

private lemma lowerCentralLieOf_leftIterComm (G : Type*) [Group G] :
    ∀ {m : ℕ} (x : Fin (m + 1) → G),
      LieRing.leftIter (fun i ↦ lowerCentralLieOf G 0
          ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol 0
            ⟨x i, by simp⟩)) =
        lowerCentralLieOf G m
          ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol m
            ⟨leftIterComm x, leftIterComm_mem_lowerCentralSeries x⟩)
  | 0, _ => by simp
  | m + 1, x => by
    let hF := isStronglyCentralFiltration_lowerCentralSeries (G := G)
    rw [LieRing.leftIter_succ]
    have ih := lowerCentralLieOf_leftIterComm G (x ∘ Fin.castSucc)
    change ⁅LieRing.leftIter (fun i ↦ lowerCentralLieOf G 0
        (hF.gradedSymbol 0 ⟨(x ∘ Fin.castSucc) i, by simp⟩)),
      lowerCentralLieOf G 0 (hF.gradedSymbol 0 ⟨x (Fin.last (m + 1)), by simp⟩)⁆ = _
    rw [ih, lowerCentralLieOf_lie]; rfl

private lemma lowerCentralLieOf_rightIterComm (G : Type*) [Group G] :
    ∀ {m : ℕ} (x : Fin (m + 1) → G),
      LieRing.rightIter (fun i ↦ lowerCentralLieOf G 0
          ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol 0
            ⟨x i, by simp⟩)) =
        lowerCentralLieOf G m
          ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol m
            ⟨rightIterComm x, rightIterComm_mem_lowerCentralSeries x⟩)
  | 0, _ => by simp
  | m + 1, x => by
    let hF := isStronglyCentralFiltration_lowerCentralSeries (G := G)
    rw [LieRing.rightIter_succ]
    have ih := lowerCentralLieOf_rightIterComm G (x ∘ Fin.succ)
    change ⁅lowerCentralLieOf G 0 (hF.gradedSymbol 0 ⟨x 0, by simp⟩),
      LieRing.rightIter (fun i ↦ lowerCentralLieOf G 0
        (hF.gradedSymbol 0 ⟨(x ∘ Fin.succ) i, by simp⟩))⁆ = _
    rw [ih, lowerCentralLieOf_lie, lowerCentralLieOf_congr (by omega : 0 + m + 1 = m + 1),
      hF.gradedPieceCongr_gradedSymbol]; rfl

private lemma lowerCentralLieOf_ellisWiegoldLeftComm (G : Type*) [Group G] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → G) (j : Fin (n + 1)) :
    LieRing.ellisWiegoldLeftBracket hn (fun i ↦ lowerCentralLieOf G 0
        ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol 0
          ⟨x i, by simp⟩)) j =
      lowerCentralLieOf G (n - 1)
        ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol (n - 1)
          ⟨ellisWiegoldLeftComm hn x j, ellisWiegoldLeftComm_mem_lowerCentralSeries hn x j⟩) := by
  let hF := isStronglyCentralFiltration_lowerCentralSeries (G := G)
  rw [LieRing.ellisWiegoldLeftBracket_def]
  split_ifs with h0 htop
  · rw [lowerCentralLieOf_rightIterComm]; congr 2; apply Subtype.ext
    dsimp only; rw [ellisWiegoldLeftComm_def, dite_eq_left h0]
  · rw [lowerCentralLieOf_leftIterComm]; congr 2; apply Subtype.ext
    dsimp only; rw [ellisWiegoldLeftComm_def, dite_eq_right h0, dite_eq_left htop]
  · rw [lowerCentralLieOf_rightIterComm, lowerCentralLieOf_leftIterComm, lowerCentralLieOf_lie,
      lowerCentralLieOf_congr (by omega : (n - j.1 - 1) + (j.1 - 1) + 1 = n - 1),
      hF.gradedPieceCongr_gradedSymbol]
    congr 2; apply Subtype.ext
    dsimp only; rw [ellisWiegoldLeftComm_def, dite_eq_right h0, dite_eq_right htop]

private def abQuotToQbarAb (G : Type*) [Group G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ commutator G) : Additive (Group.Abelianization (G ⧸ N)) →ₗ[ℤ] QbarAb G :=
  let toQ : G ⧸ N →* Group.Abelianization (G ⧸ Subgroup.center G) :=
    QuotientGroup.lift N
      ((Group.Abelianization.of (G := G ⧸ Subgroup.center G)).comp
        (QuotientGroup.mk' (Subgroup.center G))) fun _ hx ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, Group.Abelianization.ker_of,
        ← map_commutator_of_surjective (QuotientGroup.mk'_surjective _)]
      exact Subgroup.mem_map_of_mem _ (hN hx)
  (Group.Abelianization.lift toQ).toAdditive.toIntLinearMap

private theorem abQuotToQbarAb_surjective (G : Type*) [Group G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ commutator G) : Function.Surjective (abQuotToQbarAb G N hN) := fun y ↦ by
  obtain ⟨q, hq⟩ := QuotientGroup.mk'_surjective (commutator (G ⧸ Subgroup.center G)) y.toMul
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk g)), Additive.toMul.injective hq⟩

private theorem mem_ker_abQuotToQbarAb_iff (G : Type*) [Group G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ commutator G) (x : Additive (Group.Abelianization (G ⧸ N))) :
    x ∈ LinearMap.ker (abQuotToQbarAb G N hN) ↔
      ∃ c ∈ Subgroup.center G, x =
        Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk c)) := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨q, hq⟩ := QuotientGroup.mk'_surjective (commutator (G ⧸ N)) x.toMul
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hx_eq : x = Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk g)) :=
      Additive.toMul.injective hq.symm
    rw [LinearMap.mem_ker, hx_eq] at hx
    have hmem : (QuotientGroup.mk g : G ⧸ Subgroup.center G) ∈
        commutator (G ⧸ Subgroup.center G) := by
      rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker]; exact Additive.ofMul.injective hx
    rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective (Subgroup.center G))] at hmem
    obtain ⟨d, hd, hdg⟩ := hmem
    have hd1 : Group.Abelianization.of (QuotientGroup.mk d : G ⧸ N) = 1 := by
      rw [← MonoidHom.mem_ker, Group.Abelianization.ker_of,
        ← map_commutator_of_surjective (QuotientGroup.mk'_surjective N)]
      exact Subgroup.mem_map_of_mem _ hd
    refine ⟨g * d⁻¹, (QuotientGroup.eq_one_iff (g * d⁻¹)).mp (by
      change (QuotientGroup.mk g : G ⧸ Subgroup.center G) * (QuotientGroup.mk d)⁻¹ = 1
      rw [← hdg, QuotientGroup.mk'_apply, mul_inv_cancel]), ?_⟩
    rw [hx_eq, QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv, hd1, inv_one, mul_one]
  · rintro ⟨c, hc, rfl⟩
    change (Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk c)) : QbarAb G) = 0
    rw [(QuotientGroup.eq_one_iff c).mpr hc, map_one, ofMul_one]

private def abToQbarAb (G : Type*) [Group G] : Additive (Group.Abelianization G) →ₗ[ℤ] QbarAb G :=
  (Group.Abelianization.map (QuotientGroup.mk' (Subgroup.center G))).toAdditive.toIntLinearMap

private theorem abToQbarAb_surjective (G : Type*) [Group G] :
    Function.Surjective (abToQbarAb G) := fun y ↦ by
  obtain ⟨q, hq⟩ := QuotientGroup.mk'_surjective (commutator (G ⧸ Subgroup.center G)) y.toMul
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨Additive.ofMul (Group.Abelianization.of g), Additive.toMul.injective hq⟩

private theorem mem_ker_abToQbarAb_iff (G : Type*) [Group G] (a : Additive (Group.Abelianization G))
    :
    a ∈ LinearMap.ker (abToQbarAb G) ↔
      ∃ z ∈ Subgroup.center G, a = Additive.ofMul (Group.Abelianization.of z) := by
  let e := MulEquiv.toAdditive
    (MulEquiv.abelianizationCongr (QuotientGroup.quotientBot (G := G)).symm)
  have he (x : Additive (Group.Abelianization G)) : abToQbarAb G x =
    abQuotToQbarAb G ⊥ bot_le (e x) := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (commutator G) x.toMul
    rw [Additive.toMul.injective hg.symm]; rfl
  refine ⟨fun ha ↦ ?_, ?_⟩
  · obtain ⟨c, hc, hce⟩ := (mem_ker_abQuotToQbarAb_iff G ⊥ bot_le (e a)).mp
      (by rw [LinearMap.mem_ker, ← he]; exact ha)
    exact ⟨c, hc, e.injective hce⟩
  · rintro ⟨z, hz, rfl⟩
    change (Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk z)) : QbarAb G) = 0
    rw [(QuotientGroup.eq_one_iff z).mpr hz, map_one, ofMul_one]

private theorem multilinear_update_eq_of_ker_zero {A E : Type*} [AddCommGroup A]
    [AddCommGroup E] {m : ℕ} (Φ : MultilinearMap (RingHom.id ℤ) (fun _ : Fin m ↦ A) E)
    {P : A → Prop} (hzero : ∀ x i, P (x i) → Φ x = 0)
    {x y : Fin m → A} (hxy : ∀ i, P (x i - y i)) : Φ x = Φ y := by
  have step : ∀ k ≤ m, Φ (fun i ↦ if i.1 < k then y i else x i) = Φ x := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      let i₀ : Fin m := ⟨k, by omega⟩
      let w : Fin m → A := fun i ↦ if i.1 < k then y i else x i
      have hw_next : (fun i : Fin m ↦ if i.1 < k + 1 then y i else x i) =
          Function.update w i₀ (y i₀) := funext fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; simp [i₀]
        · have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
          rw [Function.update_of_ne hi]
          by_cases hlt : i.1 < k <;> simp [w, hlt, show i.1 < k + 1 ↔ i.1 < k by omega]
      have hw_curr : w = Function.update w i₀ (x i₀) := funext fun i ↦ by
        by_cases hi : i = i₀; · subst hi; simp [i₀, w]
        · rw [Function.update_of_ne hi]
      have hz : Φ (Function.update w i₀ (x i₀ - y i₀)) = 0 := hzero _ i₀ (by simpa using hxy i₀)
      have hdiff := Φ.map_update_add w i₀ (y i₀) (x i₀ - y i₀)
      rw [add_sub_cancel, ← hw_curr, hz, add_zero] at hdiff
      rw [hw_next, ← hdiff, ih (by omega)]
  exact (step m le_rfl).symm.trans (by simp)

private noncomputable def multilinearDescend {A B E : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup E] {m : ℕ} (f : A →ₗ[ℤ] B) (hf : Function.Surjective f)
    (Φ : MultilinearMap (RingHom.id ℤ) (fun _ : Fin m ↦ A) E)
    (hker : ∀ (x : Fin m → A) (i : Fin m), x i ∈ LinearMap.ker f → Φ x = 0) :
    MultilinearMap (RingHom.id ℤ) (fun _ : Fin m ↦ B) E :=
  let s : B → A := Function.surjInv hf
  have hs : ∀ b, f (s b) = b := Function.surjInv_eq hf
  have hwell : ∀ x y : Fin m → A, (∀ i, f (x i) = f (y i)) → Φ x = Φ y := fun x y hxy ↦
    multilinear_update_eq_of_ker_zero Φ hker fun i ↦ by
      rw [LinearMap.mem_ker, map_sub, hxy i, sub_self]
  { toFun := fun b ↦ Φ (fun i ↦ s (b i))
    map_update_add' := fun b i u v ↦ by
      have hc : ∀ j, f (Function.update (fun k ↦ s (b k)) i (s u + s v) j) =
          f (s (Function.update b i (u + v) j)) := fun j ↦ by by_cases hj : j = i <;> simp [hj, hs]
      rw [← hwell _ _ hc, Φ.map_update_add]
      congr 1 <;> refine hwell _ _ fun j ↦ by by_cases hj : j = i <;> simp [hj, hs]
    map_update_smul' := fun b i c u ↦ by
      have hc : ∀ j, f (Function.update (fun k ↦ s (b k)) i (c • s u) j) =
          f (s (Function.update b i (c • u) j)) := fun j ↦ by by_cases hj : j = i <;> simp [hj, hs]
      rw [← hwell _ _ hc, Φ.map_update_smul]
      congr 1; refine hwell _ _ fun j ↦ by by_cases hj : j = i <;> simp [hj, hs] }

private theorem multilinearDescend_apply {A B E : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup E] {m : ℕ} (f : A →ₗ[ℤ] B) (hf : Function.Surjective f)
    (Φ : MultilinearMap (RingHom.id ℤ) (fun _ : Fin m ↦ A) E)
    (hker : ∀ (x : Fin m → A) (i : Fin m), x i ∈ LinearMap.ker f → Φ x = 0)
    (x : Fin m → A) : multilinearDescend f hf Φ hker (fun i ↦ f (x i)) = Φ x :=
  multilinear_update_eq_of_ker_zero Φ hker fun i ↦ by
    rw [LinearMap.mem_ker, map_sub, Function.surjInv_eq hf, sub_self]

private def lowerCentralComp (G : Type*) [Group G] (k : ℕ) :
    LowerCentralLieRing G →ₗ[ℤ] LCFactor G k :=
  DirectSum.component ℤ ℕ (fun m ↦
    (isStronglyCentralFiltration_lowerCentralSeries (G := G)).GradedPiece m) k

private theorem lowerCentralComp_lowerCentralLieOf (G : Type*) [Group G] (k : ℕ)
    (v : LCFactor G k) : lowerCentralComp G k (lowerCentralLieOf G k v) = v := by
  dsimp only [lowerCentralComp]
  rw [lowerCentralLieOf_def, (isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedOf_def]
  exact DirectSum.component.lof_self ℤ k v

private def lowerCentralLieOfZero (G : Type*) [Group G] :
    Additive (Group.Abelianization G) →ₗ[ℤ] LowerCentralLieRing G :=
  (lowerCentralLieOf G 0).toIntLinearMap.comp (lowerCentralGradedPieceZeroEquiv G).symm.toLinearMap

private theorem lowerCentralLieOfZero_of (G : Type*) [Group G] (g : G) :
    lowerCentralLieOfZero G (Additive.ofMul (Group.Abelianization.of g)) = lowerCentralLieOf G 0
      ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol 0 ⟨g, by simp⟩) := by
  simp [lowerCentralLieOfZero]

private lemma leftIterComm_congr {G : Type*} [Group G] {m n : ℕ} (h : m = n)
    {f : Fin (m + 1) → G} {g : Fin (n + 1) → G}
    (hfg : ∀ i : Fin (m + 1), f i = g ⟨i.1, by omega⟩) : leftIterComm f = leftIterComm g := by
  subst h; congr 1; funext i; exact hfg i

private lemma rightIterComm_congr {G : Type*} [Group G] {m n : ℕ} (h : m = n)
    {f : Fin (m + 1) → G} {g : Fin (n + 1) → G}
    (hfg : ∀ i : Fin (m + 1), f i = g ⟨i.1, by omega⟩) : rightIterComm f = rightIterComm g := by
  subst h; congr 1; funext i; exact hfg i

private theorem leftIterComm_eq_one_of_mem_center {G : Type*} [Group G] :
    ∀ {m : ℕ} (x : Fin (m + 2) → G) (i : Fin (m + 2)),
      x i ∈ Subgroup.center G → leftIterComm x = 1
  | 0, x, i, hi => by
    fin_cases i
    · exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hi (x 1)).symm
    · exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hi (x 0))
  | m + 1, x, i, hi => by
    rw [leftIterComm_succ]
    rcases Fin.eq_or_lt_of_le (Fin.le_last i) with rfl | hlt
    · exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hi _)
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlt.ne
      rw [leftIterComm_eq_one_of_mem_center (x ∘ Fin.castSucc) j hi, commutatorElement_one_left]

private theorem rightIterComm_eq_one_of_mem_center {G : Type*} [Group G] :
    ∀ {m : ℕ} (x : Fin (m + 2) → G) (i : Fin (m + 2)),
      x i ∈ Subgroup.center G → rightIterComm x = 1
  | 0, x, i, hi => by
    fin_cases i
    · exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hi (x 1)).symm
    · exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hi (x 0))
  | m + 1, x, i, hi => by
    rw [rightIterComm_succ]
    cases i using Fin.cases with
    | zero => exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hi _).symm
    | succ j =>
      rw [rightIterComm_eq_one_of_mem_center (x ∘ Fin.succ) j hi, commutatorElement_one_right]

private theorem ellisWiegoldLeftComm_eq_one_of_mem_center {G : Type*} [Group G]
    {n : ℕ} (hn : 2 ≤ n) (x : Fin (n + 1) → G) (j i : Fin (n + 1)) (hij : i ≠ j)
    (hxi : x i ∈ Subgroup.center G) : ellisWiegoldLeftComm (by omega) x j = 1 := by
  rw [ellisWiegoldLeftComm_def]
  split_ifs with h0 htop
  · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hij (Fin.ext (h.trans h0.symm))
    rw [rightIterComm_congr (by omega : n - 1 = (n - 2) + 1)
      (g := fun k : Fin ((n - 2) + 2) ↦ x ⟨k.1 + 1, by omega⟩) (fun _ ↦ rfl)]
    exact rightIterComm_eq_one_of_mem_center _ ⟨i.1 - 1, by omega⟩
      (by simpa [Nat.sub_add_cancel hi_pos] using hxi)
  · have hi_lt : i.1 < n :=
      lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) fun h ↦ hij (Fin.ext (h.trans htop.symm))
    rw [leftIterComm_congr (by omega : n - 1 = (n - 2) + 1)
      (g := fun k : Fin ((n - 2) + 2) ↦ x ⟨k.1, by omega⟩) (fun _ ↦ rfl)]
    exact leftIterComm_eq_one_of_mem_center _ ⟨i.1, by omega⟩ hxi
  · rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · by_cases hj1 : j.1 = 1
      · rw [leftIterComm_congr (by omega : j.1 - 1 = 0) (g := fun _ : Fin 1 ↦ x i)
            (fun _ ↦ congrArg x (Fin.ext (by dsimp; omega))), leftIterComm_zero]
        exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hxi _)
      · rw [(leftIterComm_congr (by omega : j.1 - 1 = (j.1 - 2) + 1)
            (g := fun k : Fin ((j.1 - 2) + 2) ↦ x ⟨k.1, by omega⟩) (fun _ ↦ rfl)).trans
            (leftIterComm_eq_one_of_mem_center _ ⟨i.1, by omega⟩ hxi), commutatorElement_one_right]
    · exact False.elim (hij (Fin.ext heq))
    · by_cases hj_sub : n - j.1 - 1 = 0
      · rw [rightIterComm_congr hj_sub (g := fun _ : Fin 1 ↦ x i)
            (fun _ ↦ congrArg x (Fin.ext (by dsimp; omega))), rightIterComm_zero]
        exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hxi _).symm
      · rw [(rightIterComm_congr (by omega : n - j.1 - 1 = (n - j.1 - 2) + 1)
            (g := fun k : Fin ((n - j.1 - 2) + 2) ↦ x ⟨j.1 + 1 + k.1, by omega⟩)
            (fun _ ↦ rfl)).trans (rightIterComm_eq_one_of_mem_center _ ⟨i.1 - (j.1 + 1), by omega⟩
              (by simpa [Nat.add_sub_of_le hgt] using hxi)), commutatorElement_one_left]

private lemma multilinear_slice_update_add {L M E : Type*} [AddCommGroup L] [AddCommGroup M]
    [AddCommGroup E] {m n : ℕ} [DecidableEq (Fin n)]
    (Φ : MultilinearMap (RingHom.id ℤ) (fun _ : Fin m ↦ L) E)
    (ψ : M →ₗ[ℤ] L) {idx : Fin m → Fin n} (hinj : Function.Injective idx) {i : Fin n}
    (k : Fin m) (hk : idx k = i) (a : Fin n → M) (u v : M) :
    Φ (fun p ↦ ψ (Function.update a i (u + v) (idx p))) =
      Φ (fun p ↦ ψ (Function.update a i u (idx p))) +
        Φ (fun p ↦ ψ (Function.update a i v (idx p))) := by
  have hfn (w : M) : (fun p ↦ ψ (Function.update a i w (idx p))) =
      Function.update (fun p ↦ ψ (a (idx p))) k (ψ w) := funext fun p ↦ by
    by_cases hp : p = k
    · subst hp; simp [hk]
    · simp [Function.update_of_ne hp, Function.update_of_ne (fun h ↦ hp (hinj (h.trans hk.symm)))]
  simp_rw [hfn, map_add, Φ.map_update_add]

private lemma multilinear_slice_update_const {L M : Type*} [AddCommGroup L] [AddCommGroup M]
    {m n : ℕ} [DecidableEq (Fin n)] (ψ : M →ₗ[ℤ] L) {idx : Fin m → Fin n} (i : Fin n)
    (hni : ∀ k, idx k ≠ i) (a : Fin n → M) (w : M) :
    (fun k ↦ ψ (Function.update a i w (idx k))) = fun k ↦ ψ (a (idx k)) :=
  funext fun k ↦ by rw [Function.update_of_ne (hni k)]

private noncomputable def ellisWiegoldTermMultilinear (G : Type*) [Group G] (k : ℕ)
    (hk : 1 ≤ k) (j : Fin (k + 2)) :
    MultilinearMap (RingHom.id ℤ) (fun _ : Fin (k + 2) ↦ Additive (Group.Abelianization G))
      (LCFactor G k ⊗[ℤ] QbarAb G) := by
  let ψ : Additive (Group.Abelianization G) →ₗ[ℤ] LowerCentralLieRing G := lowerCentralLieOfZero G
  let evalLeft (a : Fin (k + 2) → Additive (Group.Abelianization G)) : LCFactor G k :=
    lowerCentralComp G k
      (LieRing.ellisWiegoldLeftBracket (by omega : 1 ≤ k + 1) (fun i ↦ ψ (a i)) j)
  have hadd : ∀ [DecidableEq (Fin (k + 2))]
      (a : Fin (k + 2) → Additive (Group.Abelianization G)) (i : Fin (k + 2)) (_ : i ≠ j)
      (u v : Additive (Group.Abelianization G)), evalLeft (Function.update a i (u + v)) =
        evalLeft (Function.update a i u) + evalLeft (Function.update a i v) := by
    intro _ a i hij u v
    dsimp [evalLeft]; rw [← map_add]; congr 1
    simp only [LieRing.ellisWiegoldLeftBracket_def]
    split_ifs with h0 htop
    · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hij (Fin.ext (h.trans h0.symm))
      simp_rw [← LieRing.rightIterMultilinear_apply]
      exact multilinear_slice_update_add _ ψ (fun _ _ h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)) (i := i) (k := ⟨i.1 - 1, by omega⟩)
        (Fin.ext (by dsimp; omega)) a u v
    · have hi_lt : i.1 < k + 1 :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) fun h ↦ hij (Fin.ext (h.trans htop.symm))
      simp_rw [← LieRing.leftIterMultilinear_apply]
      exact multilinear_slice_update_add _ ψ (fun _ _ h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)) (i := i) (k := ⟨i.1, by omega⟩)
        rfl a u v
    · have hj_lt : j.1 < k + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) htop
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · have hR (w : _) := multilinear_slice_update_const ψ
          (idx := fun m : Fin ((k + 1 - j.1 - 1) + 1) ↦ (⟨j.1 + 1 + m.1, by omega⟩ : Fin (k + 2)))
          i (fun m ↦ Fin.ne_of_val_ne (by dsimp; omega)) a w
        rw [hR (u + v), hR u, hR v]; simp_rw [← LieRing.leftIterMultilinear_apply]
        rw [multilinear_slice_update_add
          (LieRing.leftIterMultilinear (LowerCentralLieRing G) (j.1 - 1)) ψ
          (idx := fun m : Fin ((j.1 - 1) + 1) ↦ (⟨m.1, by omega⟩ : Fin (k + 2)))
          (fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (i := i) (k := ⟨i.1, by omega⟩) (Fin.ext rfl) a u v, lie_add]
      · exact False.elim (hij (Fin.ext heq))
      · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero h0
        have hL (w : _) := multilinear_slice_update_const ψ
          (idx := fun m : Fin ((j.1 - 1) + 1) ↦ (⟨m.1, by omega⟩ : Fin (k + 2)))
          i (fun m ↦ Fin.ne_of_val_ne (by dsimp; omega)) a w
        rw [hL (u + v), hL u, hL v]; simp_rw [← LieRing.rightIterMultilinear_apply]
        rw [multilinear_slice_update_add
          (LieRing.rightIterMultilinear (LowerCentralLieRing G) (k + 1 - j.1 - 1)) ψ
          (idx := fun m : Fin ((k + 1 - j.1 - 1) + 1) ↦ (⟨j.1 + 1 + m.1, by omega⟩ : Fin (k + 2)))
          (fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (i := i) (k := ⟨i.1 - (j.1 + 1), by omega⟩) (Fin.ext (by dsimp; omega)) a u v, add_lie]
  have hsmul : ∀ [DecidableEq (Fin (k + 2))]
      (a : Fin (k + 2) → Additive (Group.Abelianization G)) (i : Fin (k + 2)) (_ : i ≠ j)
      (c : ℤ) (u : Additive (Group.Abelianization G)),
      evalLeft (Function.update a i (c • u)) = c • evalLeft (Function.update a i u) :=
    fun {_} a i hij c u ↦ map_zsmul
      ({ toFun := fun w ↦ evalLeft (Function.update a i w)
         map_zero' := left_eq_add.mp (by have hz := hadd a i hij 0 0; rwa [zero_add] at hz)
         map_add' := hadd a i hij } : Additive (Group.Abelianization G) →+ LCFactor G k) c u
  have hconst : ∀ [DecidableEq (Fin (k + 2))]
      (a : Fin (k + 2) → Additive (Group.Abelianization G)) (u : Additive (Group.Abelianization G)),
      evalLeft (Function.update a j u) = evalLeft a := fun {_} a u ↦ by
    dsimp [evalLeft]; congr 1; simp only [LieRing.ellisWiegoldLeftBracket_def]
    split_ifs
    · rw [multilinear_slice_update_const ψ j (fun _ ↦ Fin.ne_of_val_ne (by dsimp; omega))]
    · rw [multilinear_slice_update_const ψ j (fun _ ↦ Fin.ne_of_val_ne (by dsimp; omega))]
    · rw [multilinear_slice_update_const ψ j (fun _ ↦ Fin.ne_of_val_ne (by dsimp; omega)),
        multilinear_slice_update_const ψ j (fun _ ↦ Fin.ne_of_val_ne (by dsimp; omega))]
  refine
    { toFun := fun a ↦ evalLeft a ⊗ₜ[ℤ] abToQbarAb G (a j)
      map_update_add' := fun a i u v ↦ by
        by_cases hij : i = j
        · subst hij; simp only [Function.update_self, map_add, hconst, TensorProduct.tmul_add]
        · simp only [Function.update_of_ne (Ne.symm hij), hadd a i hij u v, TensorProduct.add_tmul]
      map_update_smul' := fun a i c u ↦ by
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, map_smul, hconst, TensorProduct.tmul_smul,
            RingHom.id_apply]
        · simp only [Function.update_of_ne (Ne.symm hij), hsmul a i hij c u,
            TensorProduct.smul_tmul', RingHom.id_apply] }

private noncomputable def ellisWiegoldMultilinear (G : Type*) [Group G] (k : ℕ) (hk : 1 ≤ k) :
    MultilinearMap (RingHom.id ℤ) (fun _ : Fin (k + 2) ↦ QbarAb G) (LCFactor G k ⊗[ℤ] QbarAb G) :=
  let Φ : MultilinearMap (RingHom.id ℤ) (fun _ : Fin (k + 2) ↦ Additive (Group.Abelianization G))
      (LCFactor G k ⊗[ℤ] QbarAb G) := ∑ j : Fin (k + 2), ellisWiegoldTermMultilinear G k hk j
  multilinearDescend (abToQbarAb G) (abToQbarAb_surjective G) Φ fun a i hi ↦ by
    classical
    dsimp only [Φ]; rw [sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; change _ ⊗ₜ[ℤ] abToQbarAb G (a i) = 0
      rw [LinearMap.mem_ker.mp hi, TensorProduct.tmul_zero]
    · obtain ⟨z, hz, hza⟩ := (mem_ker_abToQbarAb_iff G (a i)).mp hi
      have hg_ex : ∀ m : Fin (k + 2), ∃ g : G, a m = Additive.ofMul (Group.Abelianization.of g) :=
        fun m ↦ let ⟨q, hq⟩ := QuotientGroup.mk'_surjective (commutator G) (a m).toMul
          ⟨q, Additive.toMul.injective hq.symm⟩
      choose g hg using hg_ex
      let g' : Fin (k + 2) → G := Function.update g i z
      have hg' : ∀ m, a m = Additive.ofMul (Group.Abelianization.of (g' m)) := fun m ↦ by
        by_cases hm : m = i <;> simp [g', hm, hza, hg]
      let hF := isStronglyCentralFiltration_lowerCentralSeries (G := G)
      have hsym : hF.gradedSymbol ((k + 1) - 1)
          ⟨ellisWiegoldLeftComm (by omega : 1 ≤ k + 1) g' j,
            ellisWiegoldLeftComm_mem_lowerCentralSeries (by omega : 1 ≤ k + 1) g' j⟩ = 0 :=
        (hF.gradedSymbol_eq_zero_iff _ _).mpr (by
          dsimp only
          rw [ellisWiegoldLeftComm_eq_one_of_mem_center (by omega : 2 ≤ k + 1) g' j i hij
            (by simp [g', hz])]
          exact one_mem _)
      have hl : LieRing.ellisWiegoldLeftBracket (by omega : 1 ≤ k + 1)
          (fun m ↦ lowerCentralLieOfZero G (a m)) j = 0 := by
        rw [show (fun m ↦ lowerCentralLieOfZero G (a m)) = fun m ↦ lowerCentralLieOf G 0
            (hF.gradedSymbol 0 ⟨g' m, by simp⟩) from
          funext fun m ↦ by rw [hg' m, lowerCentralLieOfZero_of],
          lowerCentralLieOf_ellisWiegoldLeftComm, hsym, map_zero]
      change (lowerCentralComp G k (LieRing.ellisWiegoldLeftBracket _ _ j)) ⊗ₜ[ℤ] _ = 0
      rw [hl, map_zero, TensorProduct.zero_tmul]

/-- **Ellis–Wiegold Commutator Map**: for any group `G` and `k ≥ 1`, the `ℤ`-linear map
$\bigotimes_{j=0}^{k+1} (G / Z(G))^{\mathrm{ab}} \to
(\gamma_k(G) / \gamma_{k+1}(G)) \otimes_{\mathbb{Z}} (G / Z(G))^{\mathrm{ab}}$
sending $x_0^{\mathrm{ab}} \otimes \cdots \otimes x_{k+1}^{\mathrm{ab}}$ to the iterated Jacobi
expansion $\sum_{j=0}^{k+1} \sigma_k(c_j(x)) \otimes \bar{x}_j^{\mathrm{ab}}$. -/
noncomputable def ellisWiegoldMap (G : Type*) [Group G] (k : ℕ) (hk : 1 ≤ k) :
    (⨂[ℤ] (_ : Fin (k + 2)), QbarAb G) →ₗ[ℤ] (LCFactor G k ⊗[ℤ] QbarAb G) :=
  PiTensorProduct.lift (ellisWiegoldMultilinear G k hk)

/-- Evaluation of `Group.ellisWiegoldMap G k hk` on a pure tensor of group elements
`x : Fin (k + 2) → G`. -/
theorem ellisWiegoldMap_tprod (G : Type*) [Group G] (k : ℕ) (hk : 1 ≤ k)
    (x : Fin (k + 2) → G) :
    ellisWiegoldMap G k hk (PiTensorProduct.tprod ℤ fun j ↦
        Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk (x j)))) =
      ∑ j : Fin (k + 2),
        (isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol k
          ⟨ellisWiegoldLeftComm (by omega : 1 ≤ k + 1) x j, by
            simpa using ellisWiegoldLeftComm_mem_lowerCentralSeries (by omega : 1 ≤ k + 1) x j⟩
          ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk (x j))) := by
  rw [ellisWiegoldMap, PiTensorProduct.lift.tprod]
  let a : Fin (k + 2) → Additive (Group.Abelianization G) :=
    fun j ↦ Additive.ofMul (Group.Abelianization.of (x j))
  rw [show (fun j ↦
        (Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk (x j))) : QbarAb G)) =
      fun j ↦ abToQbarAb G (a j) from rfl,
    ellisWiegoldMultilinear, multilinearDescend_apply, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (lowerCentralComp G k (LieRing.ellisWiegoldLeftBracket (by omega : 1 ≤ k + 1)
      (fun i ↦ lowerCentralLieOfZero G (a i)) j)) ⊗ₜ[ℤ] abToQbarAb G (a j) = _
  rw [show (fun i ↦ lowerCentralLieOfZero G (a i)) = fun i ↦ lowerCentralLieOf G 0
      ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol 0 ⟨x i, by simp⟩)
      from funext fun i ↦ lowerCentralLieOfZero_of G (x i),
    lowerCentralLieOf_ellisWiegoldLeftComm, lowerCentralLieOf_congr (Nat.add_sub_cancel k 1),
    lowerCentralComp_lowerCentralLieOf,
    (isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedPieceCongr_gradedSymbol]; rfl

/-- Evaluation of `Group.ellisWiegoldMap` at `k = 1` on a pure 3-tensor of group elements
`x₀, x₁, x₂ : G`. -/
theorem ellisWiegoldMap_one_tprod (G : Type*) [Group G] (x₀ x₁ x₂ : G) :
    ellisWiegoldMap G 1 le_rfl (PiTensorProduct.tprod ℤ
        ![(Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk x₀)) : QbarAb G),
          Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk x₁)),
          Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk x₂))]) =
      (isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol 1
          ⟨⁅x₀, x₁⁆, top_lowerCentralSeries_one (G := G) ▸
            commutator_mem_commutator (mem_top x₀) (mem_top x₁)⟩ ⊗ₜ[ℤ]
          (Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk x₂)) : QbarAb G) +
        (isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol 1
            ⟨⁅x₁, x₂⁆, top_lowerCentralSeries_one (G := G) ▸
              commutator_mem_commutator (mem_top x₁) (mem_top x₂)⟩ ⊗ₜ[ℤ]
            (Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk x₀)) : QbarAb G) +
          (isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol 1
              ⟨⁅x₂, x₀⁆, top_lowerCentralSeries_one (G := G) ▸
                commutator_mem_commutator (mem_top x₂) (mem_top x₀)⟩ ⊗ₜ[ℤ]
              (Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk x₁)) : QbarAb G) := by
  have ht : ![(Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk x₀)) : QbarAb G),
      Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk x₁)),
      Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk x₂))] =
      fun j : Fin 3 ↦ Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk (![x₀, x₁,
        x₂] j))) :=
    funext fun j ↦ by fin_cases j <;> rfl
  rw [ht, ellisWiegoldMap_tprod G 1 le_rfl ![x₀, x₁, x₂], Fin.sum_univ_three]
  have h0 : ellisWiegoldLeftComm (n := 2) (by omega) ![x₀, x₁, x₂] 0 = ⁅x₁, x₂⁆ := by
    simp [ellisWiegoldLeftComm]
  have h1 : ellisWiegoldLeftComm (n := 2) (by omega) ![x₀, x₁, x₂] 1 = ⁅x₂, x₀⁆ := by
    simp [ellisWiegoldLeftComm]
  have h2 : ellisWiegoldLeftComm (n := 2) (by omega) ![x₀, x₁, x₂] 2 = ⁅x₀, x₁⁆ := by
    simp [ellisWiegoldLeftComm]
  simp_rw [h0, h1, h2]
  dsimp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; abel

private noncomputable def threeTensorToPiTensor (M : Type*) [AddCommGroup M] :
    (M ⊗[ℤ] M ⊗[ℤ] M) →ₗ[ℤ] (⨂[ℤ] (_ : Fin 3), M) :=
  let h0 (a b c : M) : ![a, b, c] = Function.update ![0, b, c] 0 a := by ext i; fin_cases i <;> rfl
  let h1 (a b c : M) : ![a, b, c] = Function.update ![a, 0, c] 1 b := by ext i; fin_cases i <;> rfl
  let h2 (a b c : M) : ![a, b, c] = Function.update ![a, b, 0] 2 c := by ext i; fin_cases i <;> rfl
  let t := PiTensorProduct.tprod ℤ (s := fun _ : Fin 3 ↦ M)
  let mk₃ : M →ₗ[ℤ] M →ₗ[ℤ] (M →ₗ[ℤ] (⨂[ℤ] (_ : Fin 3), M)) :=
    LinearMap.mk₂ ℤ (fun u v ↦
      { toFun := fun w ↦ t ![u, v, w]
        map_add' := fun w₁ w₂ ↦ by rw [h2 u v (w₁ + w₂), h2 u v w₁, h2 u v w₂, t.map_update_add]
        map_smul' := fun c w ↦ by rw [h2 u v (c • w), h2 u v w, t.map_update_smul] })
      (fun u₁ u₂ v ↦ LinearMap.ext fun w ↦ by
        dsimp; rw [h0 (u₁ + u₂) v w, h0 u₁ v w, h0 u₂ v w, t.map_update_add])
      (fun c u v ↦ LinearMap.ext fun w ↦ by
        dsimp; rw [h0 (c • u) v w, h0 u v w, t.map_update_smul, RingHom.id_apply])
      (fun u v₁ v₂ ↦ LinearMap.ext fun w ↦ by
        dsimp; rw [h1 u (v₁ + v₂) w, h1 u v₁ w, h1 u v₂ w, t.map_update_add])
      (fun c u v ↦ LinearMap.ext fun w ↦ by
        dsimp; rw [h1 u (c • v) w, h1 u v w, t.map_update_smul, RingHom.id_apply])
  TensorProduct.lift (TensorProduct.lift mk₃)

private theorem threeTensorToPiTensor_tmul (M : Type*) [AddCommGroup M] (u v w : M) :
    threeTensorToPiTensor M ((u ⊗ₜ[ℤ] v) ⊗ₜ[ℤ] w) = PiTensorProduct.tprod ℤ ![u, v, w] := by rfl

private theorem threeTensorToPiTensor_surjective (M : Type*) [AddCommGroup M] :
    Function.Surjective (threeTensorToPiTensor M) := fun y ↦ by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    refine ⟨r • ((f 0 ⊗ₜ[ℤ] f 1) ⊗ₜ[ℤ] f 2), ?_⟩
    have hf : ![f 0, f 1, f 2] = f := by funext i; fin_cases i <;> rfl
    rw [map_smul, threeTensorToPiTensor_tmul, hf]
  | add x y hx hy => obtain ⟨ax, rfl⟩ := hx; obtain ⟨ay, rfl⟩ := hy; exact ⟨ax + ay, map_add _ _ _⟩

/-- Curried $3$-tensor version of `Group.ellisWiegoldMap` at `k = 1`. -/
noncomputable def ellisWiegoldMapTwo (G : Type*) [Group G] :
    (QbarAb G ⊗[ℤ] QbarAb G ⊗[ℤ] QbarAb G) →ₗ[ℤ] (LCFactor G 1 ⊗[ℤ] QbarAb G) :=
  (ellisWiegoldMap G 1 le_rfl).comp (threeTensorToPiTensor (QbarAb G))

@[simp, grind =]
theorem ellisWiegoldMapTwo_tmul (G : Type*) [Group G] (u v w : QbarAb G) :
    ellisWiegoldMapTwo G ((u ⊗ₜ[ℤ] v) ⊗ₜ[ℤ] w) =
      ellisWiegoldMap G 1 le_rfl (PiTensorProduct.tprod ℤ ![u, v, w]) := by rfl

/-- Explicit evaluation of `Group.ellisWiegoldMapTwo` on group elements `x₀, x₁, x₂ : G`. -/
theorem ellisWiegoldMapTwo_tmul_of (G : Type*) [Group G] (x₀ x₁ x₂ : G) :
    ellisWiegoldMapTwo G
        (((Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk x₀)) : QbarAb G) ⊗ₜ[ℤ]
          Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk x₁))) ⊗ₜ[ℤ]
          Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk x₂))) =
      (isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol 1
          ⟨⁅x₀, x₁⁆, top_lowerCentralSeries_one (G := G) ▸
            commutator_mem_commutator (mem_top x₀) (mem_top x₁)⟩ ⊗ₜ[ℤ]
          (Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk x₂)) : QbarAb G) +
        (isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol 1
            ⟨⁅x₁, x₂⁆, top_lowerCentralSeries_one (G := G) ▸
              commutator_mem_commutator (mem_top x₁) (mem_top x₂)⟩ ⊗ₜ[ℤ]
            (Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk x₀)) : QbarAb G) +
          (isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol 1
              ⟨⁅x₂, x₀⁆, top_lowerCentralSeries_one (G := G) ▸
                commutator_mem_commutator (mem_top x₂) (mem_top x₀)⟩ ⊗ₜ[ℤ]
              (Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk x₁)) : QbarAb G) := by
  rw [ellisWiegoldMapTwo_tmul, ellisWiegoldMap_one_tprod]

/-- `Group.ellisWiegoldMapTwo G` has the same range as `Group.ellisWiegoldMap G 1 le_rfl`. -/
theorem range_ellisWiegoldMapTwo_eq (G : Type*) [Group G] :
    LinearMap.range (ellisWiegoldMapTwo G) = LinearMap.range (ellisWiegoldMap G 1 le_rfl) :=
  LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (threeTensorToPiTensor_surjective (QbarAb G)))

end EllisWiegoldMap

/-! ## 2. Descent of Ganea's Map and Kernel Inclusion -/

section GaneaDescent

/-- The central subgroup `γ_k(G) / γ_{k+1}(G)` inside `G / γ_{k+1}(G)`. -/
def lcFactorSubgroup (G : Type*) [Group G] (k : ℕ) :
    Subgroup (G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) :=
  ((⊤ : Subgroup G).lowerCentralSeries k).map
    (QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (k + 1)))

/-- Defining expression for `Group.lcFactorSubgroup`. -/
theorem lcFactorSubgroup_def (G : Type*) [Group G] (k : ℕ) :
    lcFactorSubgroup G k = ((⊤ : Subgroup G).lowerCentralSeries k).map
      (QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (k + 1))) := by rfl

/-- `lcFactorSubgroup G k` is central in `G ⧸ γ_{k+1}(G)`. -/
theorem lcFactorSubgroup_le_center (G : Type*) [Group G] (k : ℕ) :
    lcFactorSubgroup G k ≤
      Subgroup.center (G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Subgroup.mem_center_iff]; intro v; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
  exact (QuotientGroup.commute_mk_iff.mpr (by
    rw [lowerCentralSeries_succ]; exact commutator_mem_commutator hx (mem_top g))).symm.eq

/-- `lcFactorSubgroup G k` is normal in `G ⧸ γ_{k+1}(G)`. -/
instance instNormalLcFactorSubgroup (G : Type*) [Group G] (k : ℕ) :
    (lcFactorSubgroup G k).Normal :=
  normal_of_le_center (lcFactorSubgroup_le_center G k)

/-- `lcFactorSubgroup G k` carries a canonical `CommGroup` structure from centrality. -/
noncomputable instance instCommGroupLcFactorSubgroup (G : Type*) [Group G] (k : ℕ) :
    CommGroup ↥(lcFactorSubgroup G k) :=
  Subgroup.commGroupOfLeCenter (lcFactorSubgroup_le_center G k)

/-- Canonical `ℤ`-linear equivalence `LCFactor G k ≃ₗ[ℤ] Additive ↥(lcFactorSubgroup G k)`. -/
noncomputable def lcFactorEquiv (G : Type*) [Group G] (k : ℕ) :
    LCFactor G k ≃ₗ[ℤ] Additive ↥(lcFactorSubgroup G k) := by
  classical
  let hF := isStronglyCentralFiltration_lowerCentralSeries (G := G)
  let φ : ↥((⊤ : Subgroup G).lowerCentralSeries k) →* ↥(lcFactorSubgroup G k) :=
    { toFun := fun x ↦ ⟨QuotientGroup.mk x.1,
        by rw [lcFactorSubgroup_def]; exact Subgroup.mem_map_of_mem _ x.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }
  have hker_eq : ∀ x₁ x₂ : ↥((⊤ : Subgroup G).lowerCentralSeries k),
      hF.gradedSymbol k x₁ = hF.gradedSymbol k x₂ → φ x₁ = φ x₂ := fun _ _ h ↦
    Subtype.ext (QuotientGroup.eq.mpr ((hF.gradedSymbol_eq_gradedSymbol_iff k _ _).mp h))
  let pick (u : LCFactor G k) := Classical.choose (hF.gradedSymbol_surjective k u)
  have hpick (u : LCFactor G k) : hF.gradedSymbol k (pick u) = u :=
    Classical.choose_spec (hF.gradedSymbol_surjective k u)
  let toAddHom : LCFactor G k →+ Additive ↥(lcFactorSubgroup G k) :=
    { toFun := fun u ↦ Additive.ofMul (φ (pick u))
      map_zero' := Additive.toMul.injective <| by
        rw [toMul_ofMul, toMul_zero, ← map_one φ]
        exact hker_eq (pick 0) 1 ((hpick 0).trans (hF.gradedSymbol_one k).symm)
      map_add' := fun u₁ u₂ ↦ Additive.toMul.injective <| by
        rw [toMul_ofMul, toMul_add, toMul_ofMul, toMul_ofMul, ← map_mul φ]
        exact hker_eq (pick (u₁ + u₂)) (pick u₁ * pick u₂)
          ((hpick _).trans (by rw [hF.gradedSymbol_mul, hpick, hpick])) }
  refine (AddEquiv.ofBijective toAddHom ⟨fun u₁ u₂ h12 ↦ ?_, fun v ↦ ?_⟩).toIntLinearEquiv
  · rw [← hpick u₁, ← hpick u₂]
    exact (hF.gradedSymbol_eq_gradedSymbol_iff k _ _).mpr
      (QuotientGroup.eq.mp (congrArg Subtype.val (Additive.ofMul.injective h12)))
  · obtain ⟨x, hx, hxy⟩ := v.toMul.2
    exact ⟨hF.gradedSymbol k ⟨x, hx⟩, Additive.toMul.injective
      (Subtype.ext ((congrArg Subtype.val (hker_eq _ ⟨x, hx⟩ (hpick _))).trans hxy))⟩

@[grind =]
theorem lcFactorEquiv_gradedSymbol (G : Type*) [Group G] (k : ℕ)
    (x : ↥((⊤ : Subgroup G).lowerCentralSeries k)) :
    lcFactorEquiv G k
        ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol k x) =
      Additive.ofMul (⟨QuotientGroup.mk x.1, by
        rw [lcFactorSubgroup_def]; exact Subgroup.mem_map_of_mem _ x.2⟩ :
        ↥(lcFactorSubgroup G k)) := by
  let hF := isStronglyCentralFiltration_lowerCentralSeries (G := G)
  exact Additive.toMul.injective <| Subtype.ext <| QuotientGroup.eq.mpr
    ((hF.gradedSymbol_eq_gradedSymbol_iff k _ x).mp
      (Classical.choose_spec (hF.gradedSymbol_surjective k (hF.gradedSymbol k x))))

/-- For `k ≥ 1`, Ganea's pairing on `(G ⧸ γ_{k+1}(G), lcFactorSubgroup G k)` annihilates
`z ⊗ (q_k c)ᵃᵇ` whenever `c ∈ Subgroup.center G`. -/
theorem ganeaMap_lcFactorSubgroup_tmul_center_eq_zero (G : Type*) [Group G] {k : ℕ}
    (hk : 1 ≤ k) (z : ↥(lcFactorSubgroup G k)) {c : G} (hc : c ∈ Subgroup.center G) :
    ganeaMap (lcFactorSubgroup_le_center G k)
        (Additive.ofMul z ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk c))) =
          0 := by
  let qk := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (k + 1))
  have hc_mem : qk c ∈ Subgroup.center (G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) := by
    rw [Subgroup.mem_center_iff]; intro v; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
    rw [← QuotientGroup.mk'_apply ((⊤ : Subgroup G).lowerCentralSeries (k + 1)) g,
      ← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hc g]
  have hz_ab : Group.Abelianization.of (z : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) =
    1 := by
    rw [← MonoidHom.mem_ker, Group.Abelianization.ker_of,
      ← map_commutator_of_surjective (QuotientGroup.mk'_surjective _)]
    obtain ⟨x, hx, hxz⟩ := z.2
    rw [← hxz]; exact Subgroup.mem_map_of_mem _ (top_lowerCentralSeries_one (G := G) ▸
      (⊤ : Subgroup G).lowerCentralSeries_antitone hk hx)
  let C := Subgroup.center (G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1))
  let _ : CommGroup ↥C := Subgroup.commGroupOfLeCenter (le_refl C)
  have heq : ganeaMap (lcFactorSubgroup_le_center G k)
        (Additive.ofMul z ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk c))) =
      -ganeaMap (le_refl C) (Additive.ofMul (⟨qk c, hc_mem⟩ : ↥C) ⊗ₜ[ℤ]
        Additive.ofMul (Group.Abelianization.of z.1)) := by
    rw [ganeaMap_tmul_of, ganeaMap_tmul_of, ← map_neg]; congr 1; apply Subtype.ext
    change Finsupp.single (z.1, QuotientGroup.mk c) 1 - Finsupp.single (QuotientGroup.mk c, z.1) 1 =
      -(Finsupp.single (qk c, z.1) 1 - Finsupp.single (z.1, qk c) 1)
    rw [neg_sub]; rfl
  rw [heq, hz_ab, ofMul_one, TensorProduct.tmul_zero, map_zero, neg_zero]

private lemma lowerCentralSeries_succ_le_commutator (G : Type*) [Group G] (k : ℕ) (hk : 1 ≤ k) :
    (⊤ : Subgroup G).lowerCentralSeries (k + 1) ≤ commutator G := by
  rw [← top_lowerCentralSeries_one]; exact (⊤ : Subgroup G).lowerCentralSeries_antitone (by omega)

private noncomputable def ellisWiegoldGaneaPairZ (G : Type*) [Group G] (k : ℕ) (hk : 1 ≤ k)
    (z : Additive ↥(lcFactorSubgroup G k)) :
    QbarAb G →ₗ[ℤ] SchurMultiplier (G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) :=
  let N := (⊤ : Subgroup G).lowerCentralSeries (k + 1)
  let abHToQ := abQuotToQbarAb G N (lowerCentralSeries_succ_le_commutator G k hk)
  let eQ := abHToQ.quotKerEquivOfSurjective
    (abQuotToQbarAb_surjective G N (lowerCentralSeries_succ_le_commutator G k hk))
  (Submodule.liftQ (LinearMap.ker abHToQ)
    ((ganeaMap (lcFactorSubgroup_le_center G k)).comp (TensorProduct.mk ℤ _ _ z))
    fun x hx ↦ by
      obtain ⟨c, hc, rfl⟩ :=
        (mem_ker_abQuotToQbarAb_iff G N (lowerCentralSeries_succ_le_commutator G k hk) x).mp hx
      exact ganeaMap_lcFactorSubgroup_tmul_center_eq_zero G hk z.toMul hc).comp
    eQ.symm.toLinearMap

private theorem ellisWiegoldGaneaPairZ_apply (G : Type*) [Group G] (k : ℕ) (hk : 1 ≤ k)
    (z : Additive ↥(lcFactorSubgroup G k)) (g : G) :
    ellisWiegoldGaneaPairZ G k hk z
        (Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk g))) =
      ganeaMap (lcFactorSubgroup_le_center G k)
        (z ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk g))) := by
  let N := (⊤ : Subgroup G).lowerCentralSeries (k + 1)
  let abH := abQuotToQbarAb G N (lowerCentralSeries_succ_le_commutator G k hk)
  let x : Additive (Group.Abelianization (G ⧸ N)) :=
    Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk g))
  have hmk : (abH.quotKerEquivOfSurjective (abQuotToQbarAb_surjective G N _)).symm (abH x) =
      Submodule.Quotient.mk x := (LinearEquiv.symm_apply_eq _).mpr rfl
  rw [show (Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk g)) : QbarAb G) =
    abH x from rfl,
    ellisWiegoldGaneaPairZ]
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]; rw [hmk, Submodule.liftQ_apply]; rfl

/-- Descent of Ganea's pairing on `(G ⧸ γ_{k+1}(G), lcFactorSubgroup G k)` to
`LCFactor G k ⊗[ℤ] QbarAb G →ₗ[ℤ] SchurMultiplier (G ⧸ γ_{k+1}(G))`. -/
noncomputable def ellisWiegoldGaneaMap (G : Type*) [Group G] (k : ℕ) (hk : 1 ≤ k) :
    (LCFactor G k ⊗[ℤ] QbarAb G) →ₗ[ℤ]
      SchurMultiplier (G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) :=
  TensorProduct.lift
    ((AddMonoidHom.mk' (fun u ↦ ellisWiegoldGaneaPairZ G k hk (lcFactorEquiv G k u))
      fun u₁ u₂ ↦ LinearMap.ext fun y ↦ by
        obtain ⟨x, rfl⟩ := abToQbarAb_surjective G y
        obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (commutator G) x.toMul
        have hx : x = Additive.ofMul (Group.Abelianization.of g) := Additive.toMul.injective hg.symm
        rw [hx]
        simp only [show abToQbarAb G (Additive.ofMul (Group.Abelianization.of g)) =
            Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk g)) from rfl,
              LinearMap.add_apply,
          map_add, ellisWiegoldGaneaPairZ_apply, TensorProduct.add_tmul]).toIntLinearMap)

@[grind =]
theorem ellisWiegoldGaneaMap_tmul_of (G : Type*) [Group G] (k : ℕ) (hk : 1 ≤ k)
    (u : LCFactor G k) (g : G) :
    ellisWiegoldGaneaMap G k hk
        (u ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk g))) =
      ganeaMap (lcFactorSubgroup_le_center G k)
        (lcFactorEquiv G k u ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk g))) :=
  ellisWiegoldGaneaPairZ_apply G k hk (lcFactorEquiv G k u) g

/-- `Group.ellisWiegoldGaneaMap G k hk` has the same range as Ganea's pairing on
`(G ⧸ γ_{k+1}(G), lcFactorSubgroup G k)`. -/
theorem range_ellisWiegoldGaneaMap_eq (G : Type*) [Group G] (k : ℕ) (hk : 1 ≤ k) :
    LinearMap.range (ellisWiegoldGaneaMap G k hk) =
      LinearMap.range (ganeaMap (lcFactorSubgroup_le_center G k)) := by
  let N := (⊤ : Subgroup G).lowerCentralSeries (k + 1)
  let compMap := TensorProduct.map (lcFactorEquiv G k).symm.toLinearMap
    (abQuotToQbarAb G N (lowerCentralSeries_succ_le_commutator G k hk))
  have hsurj : Function.Surjective compMap := TensorProduct.map_surjective
    (lcFactorEquiv G k).symm.surjective
    (abQuotToQbarAb_surjective G N (lowerCentralSeries_succ_le_commutator G k hk))
  have hcomp : (ellisWiegoldGaneaMap G k hk).comp compMap =
      ganeaMap (lcFactorSubgroup_le_center G k) := by
    refine TensorProduct.ext' fun z x ↦ ?_
    obtain ⟨q, hq⟩ := QuotientGroup.mk'_surjective (commutator (G ⧸ N)) x.toMul
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [Additive.toMul.injective hq.symm]
    change ellisWiegoldGaneaMap G k hk ((lcFactorEquiv G k).symm z ⊗ₜ[ℤ]
        Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk g))) = _
    rw [ellisWiegoldGaneaMap_tmul_of, LinearEquiv.apply_symm_apply]; rfl
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩; obtain ⟨x, rfl⟩ := hsurj y; exact ⟨x, (DFunLike.congr_fun hcomp x).symm⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨compMap x, DFunLike.congr_fun hcomp x⟩

section InjectivityHelper
universe u
attribute [local instance] TauCeti.trivialMulDistribMulAction

private theorem exists_centralExtension_injective_schurTransgression' (G : Type u) [Group G] :
    ∃ (E : Type u) (_ : Group E) (p : E →* G) (hp : p.IsCentralExtension),
      Function.Injective hp.schurTransgression := by
  classical
  have _ : Module.Free ℤ ↥(LinearMap.range (Group.barD₂ G)) :=
    Submodule.free_of_isPrincipalIdealRing (LinearMap.range (Group.barD₂ G))
  obtain ⟨σ₀, hσ₀⟩ := Module.projective_lifting_property (Group.barD₂ G).rangeRestrict
    LinearMap.id (LinearMap.surjective_rangeRestrict (Group.barD₂ G))
  have hbar_σ₀ (y : _) : Group.barD₂ G (σ₀ y) = y.1 :=
    congrArg Subtype.val (DFunLike.congr_fun hσ₀ y)
  let e₁ : ↥(LinearMap.range (Group.barD₂ G)) :=
    ⟨Finsupp.single 1 1, LinearMap.mem_range.mpr ⟨Finsupp.single (1, 1) 1, by simp⟩⟩
  let σ : ↥(LinearMap.range (Group.barD₂ G)) →ₗ[ℤ] (G × G →₀ ℤ) :=
    σ₀ + (LinearMap.toSpanSingleton ℤ (G × G →₀ ℤ) (Finsupp.single (1, 1) 1 - σ₀ e₁)).comp
      ((Finsupp.lapply (1 : G)).comp (LinearMap.range (Group.barD₂ G)).subtype)
  have hbar_σ (y : _) : Group.barD₂ G (σ y) = y.1 := by simp [σ, hbar_σ₀ y, hbar_σ₀ e₁, e₁]
  let dRange := (Group.barD₂ G).rangeRestrict
  have hmem (w : G × G →₀ ℤ) : w - σ (dRange w) ∈ LinearMap.ker (Group.barD₂ G) := by
    rw [LinearMap.mem_ker, map_sub, hbar_σ]; exact sub_self _
  let πRetr : (G × G →₀ ℤ) →ₗ[ℤ] Group.SchurMultiplier G := Group.SchurMultiplier.mk.comp
    ((LinearMap.id - σ.comp dRange).codRestrict (LinearMap.ker (Group.barD₂ G)) hmem)
  have hretr_cycle (z : ↥(LinearMap.ker (Group.barD₂ G))) :
      πRetr z.1 = Group.SchurMultiplier.mk z :=
    congrArg Group.SchurMultiplier.mk <| Subtype.ext <| by
      change z.1 - σ (dRange z.1) = z.1
      rw [show dRange z.1 = 0 from Subtype.ext (LinearMap.mem_ker.mp z.2), map_zero, sub_zero]
  have hretr_barD₃ (y : G × G × G →₀ ℤ) : πRetr (Group.barD₃ G y) = 0 :=
    Group.SchurMultiplier.mk_eq_zero_iff.mpr <| by
      change Group.barD₃ G y - σ (dRange (Group.barD₃ G y)) ∈ _
      rw [show dRange (Group.barD₃ G y) = 0 from Subtype.ext (Group.barD₂_barD₃ y),
        map_zero, sub_zero]; exact ⟨y, rfl⟩
  have hretr_one_one : πRetr (Finsupp.single (1, 1) 1) = 0 :=
    Group.SchurMultiplier.mk_eq_zero_iff.mpr <| by
      have hσ_one : σ e₁ = Finsupp.single (1, 1) 1 := by
        change σ₀ e₁ + (Finsupp.single (1 : G) (1 : ℤ) 1) • (Finsupp.single (1, 1) 1 - σ₀ e₁) = _
        simp
      change Finsupp.single ((1 : G), (1 : G)) 1 - σ (dRange (Finsupp.single (1, 1) 1)) ∈ _
      rw [show dRange (Finsupp.single (1, 1) 1) = e₁ from Subtype.ext (by simp [dRange, e₁]),
        hσ_one, sub_self]; exact zero_mem _
  let M : Type u := Multiplicative (Group.SchurMultiplier G)
  let α₀ : TauCeti.FactorSet G M :=
    { toFun p := Multiplicative.ofAdd (πRetr (Finsupp.single p 1))
      isMulCocycle₂' g h j := by
        rw [TauCeti.trivialMulDistribMulAction_smul]; apply Multiplicative.toAdd.injective
        rw [toAdd_mul, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
        have h0 := hretr_barD₃ (Finsupp.single (g, h, j) 1)
        rw [Group.barD₃_single, map_sub, map_add, map_sub] at h0
        exact sub_eq_zero.mp (by rw [← neg_zero, ← h0]; abel)
      map_one_one' := Multiplicative.toAdd.injective (by simpa using hretr_one_one) }
  let pHom : α₀.Extension →* G := TauCeti.FactorSet.rightHom α₀
  have hpHom : pHom.IsCentralExtension :=
    ⟨TauCeti.FactorSet.rightHom_surjective α₀, by
      rw [← TauCeti.FactorSet.range_inl_eq_ker_rightHom]
      exact α₀.inl_range_le_center TauCeti.trivialMulDistribMulAction_smul⟩
  let s₀ : G → α₀.Extension := α₀.canonicalSection
  have hs₀ : ∀ g, pHom (s₀ g) = g := fun g ↦ by simp [pHom, s₀]
  have hτ_hom (x : M) :
      (hpHom.schurTransgression x : α₀.Extension) = TauCeti.FactorSet.inl α₀ x := by
    obtain ⟨z, hz⟩ := Group.SchurMultiplier.mk_surjective (Multiplicative.toAdd x)
    rw [Multiplicative.toAdd.injective (by simpa using hz.symm :
      x.toAdd = (Multiplicative.ofAdd (Group.SchurMultiplier.mk z)).toAdd),
      hpHom.schurTransgression_ofAdd_mk hs₀ z]
    let _ : CommGroup ↥pHom.ker := MonoidHom.IsCentralExtension.kerCommGroup hpHom
    let inlAdd : Group.SchurMultiplier G →+ Additive ↥pHom.ker :=
      { toFun a := Additive.ofMul ((TauCeti.FactorSet.inl α₀).codRestrict pHom.ker (fun m ↦ by
          rw [← TauCeti.FactorSet.range_inl_eq_ker_rightHom]; exact ⟨m, rfl⟩)
          (Multiplicative.ofAdd a))
        map_zero' := Additive.toMul.injective (Subtype.ext (map_one _))
        map_add' _ _ := Additive.toMul.injective (Subtype.ext (map_mul _ _ _)) }
    have hchain : hpHom.sectionChainMap s₀ hs₀ = inlAdd.comp πRetr.toAddMonoidHom := by
      refine Finsupp.addHom_ext' fun ⟨g₁, g₂⟩ ↦ AddMonoidHom.ext_int ?_
      simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, LinearMap.toAddMonoidHom_coe]
      rw [MonoidHom.IsCentralExtension.sectionChainMap_single_one]
      refine Additive.toMul.injective (Subtype.ext ?_)
      rw [toMul_ofMul, MonoidHom.IsCentralExtension.coe_sectionFactor]
      have hsec := congrArg (· * (α₀.canonicalSection (g₁ * g₂))⁻¹)
        (α₀.canonicalSection_mul g₁ g₂)
      rwa [mul_inv_cancel_right] at hsec
    rw [DFunLike.congr_fun hchain z.1]
    change ((Additive.toMul (inlAdd (πRetr z.1)) : ↥pHom.ker) : α₀.Extension) = _
    rw [hretr_cycle z]; rfl
  exact ⟨α₀.Extension, inferInstance, pHom, hpHom, fun x₁ x₂ h12 ↦
    TauCeti.FactorSet.inl_injective α₀ (by rw [← hτ_hom x₁, ← hτ_hom x₂, h12])⟩

end InjectivityHelper

/-- **Ellis–Wiegold Kernel Inclusion**: `(ellisWiegoldGaneaMap G k hk).comp
(ellisWiegoldMap G k hk) = 0`, proved via `ellisWiegoldJacobiSum_eq_zero` in
`LowerCentralLieRing E` for a central extension `E` of `G ⧸ γ_{k+1}(G)`. -/
theorem ellisWiegoldGaneaMap_comp_ellisWiegoldMap_eq_zero (G : Type*) [Group G] (k : ℕ)
    (hk : 1 ≤ k) : (ellisWiegoldGaneaMap G k hk).comp (ellisWiegoldMap G k hk) = 0 := by
  classical
  let H := G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1)
  let qk : G →* H := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (k + 1))
  obtain ⟨E, _, p, hp, hinj⟩ := exists_centralExtension_injective_schurTransgression' H
  let s : H → E := Function.surjInv hp.surjective
  have hs : ∀ h, p (s h) = h := Function.surjInv_eq hp.surjective
  have hH_bot : (⊤ : Subgroup H).lowerCentralSeries (k + 1) = ⊥ := by
    rw [← Subgroup.map_top_of_surjective qk (QuotientGroup.mk'_surjective _),
      ← Subgroup.map_lowerCentralSeries, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  have hE_le : (⊤ : Subgroup E).lowerCentralSeries (k + 1) ≤ p.ker := by
    rw [← Subgroup.map_eq_bot_iff, ← le_bot_iff, Subgroup.map_lowerCentralSeries, ← hH_bot]
    exact Subgroup.lowerCentralSeries_mono _ le_top
  have hE_bot : (⊤ : Subgroup E).lowerCentralSeries (k + 2) = ⊥ := by
    rw [lowerCentralSeries_succ, eq_bot_iff, Subgroup.commutator_le]
    exact fun a ha b _ ↦ commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp (hp.ker_le_center (hE_le ha)) b).symm
  refine PiTensorProduct.ext (MultilinearMap.ext fun f ↦ ?_)
  have hx_ex : ∀ j : Fin (k + 2), ∃ g : G,
      (Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk g)) : QbarAb G) = f j := fun j ↦
    let ⟨a, ha⟩ := abToQbarAb_surjective G (f j)
    let ⟨g, hg⟩ := QuotientGroup.mk'_surjective (commutator G) a.toMul
    ⟨g, by rw [← ha, Additive.toMul.injective hg.symm]; rfl⟩
  choose x hx using hx_ex
  change (ellisWiegoldGaneaMap G k hk) (ellisWiegoldMap G k hk (PiTensorProduct.tprod ℤ f)) = 0
  rw [show f = fun j ↦ Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk (x j))) from
    funext fun j ↦ (hx j).symm, ellisWiegoldMap_tprod G k hk x, map_sum]
  let y : Fin (k + 2) → E := fun j ↦ s (qk (x j))
  have hp_comm (j : Fin (k + 2)) : p (ellisWiegoldLeftComm (by omega : 1 ≤ k + 1) y j) =
      qk (ellisWiegoldLeftComm (by omega : 1 ≤ k + 1) x j) := by
    rw [map_ellisWiegoldLeftComm p, map_ellisWiegoldLeftComm qk]; congr 1; exact funext fun i ↦ hs _
  have hterm_mem (j : Fin (k + 2)) : ⁅ellisWiegoldLeftComm (by omega : 1 ≤ k + 1) y j, y j⁆ ∈
      (⊤ : Subgroup E).lowerCentralSeries (k + 1) := by
    have hm := ellisWiegoldLeftComm_mem_lowerCentralSeries (by omega : 1 ≤ k + 1) y j
    rw [Nat.add_sub_cancel] at hm; rw [lowerCentralSeries_succ]
    exact commutator_mem_commutator hm (mem_top _)
  let _ : CommGroup ↥p.ker := MonoidHom.IsCentralExtension.kerCommGroup hp
  let zTerm (j : Fin (k + 2)) : ↥p.ker :=
    ⟨⁅ellisWiegoldLeftComm (by omega : 1 ≤ k + 1) y j, y j⁆, hE_le (hterm_mem j)⟩
  have hτ_prod :
      hp.schurTransgression (Multiplicative.ofAdd (∑ j : Fin (k + 2), ellisWiegoldGaneaMap G k hk
        ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol k
          ⟨ellisWiegoldLeftComm (by omega : 1 ≤ k + 1) x j, by
            simpa using ellisWiegoldLeftComm_mem_lowerCentralSeries (by omega : 1 ≤ k + 1) x j⟩
          ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk (x j)))))) =
        ∏ j : Fin (k + 2), zTerm j := by
    rw [ofAdd_sum, map_prod]; refine Finset.prod_congr rfl fun j _ ↦ Subtype.ext ?_
    rw [ellisWiegoldGaneaMap_tmul_of, lcFactorEquiv_gradedSymbol,
      schurTransgression_ganeaMap_tmul hp (lcFactorSubgroup_le_center G k) hs]
    exact MonoidHom.commutatorElement_eq_of_ker_le_center hp.ker_le_center
      (by rw [hs, hp_comm]; rfl) rfl
  let hFE := isStronglyCentralFiltration_lowerCentralSeries (G := E)
  have hjac := LieRing.ellisWiegoldJacobiSum_eq_zero (n := k + 1) (by omega)
    (fun i ↦ lowerCentralLieOf E 0 (hFE.gradedSymbol 0 ⟨y i, by simp⟩))
  rw [LieRing.ellisWiegoldJacobiSum_def] at hjac
  have hjac_term (j : Fin (k + 2)) :
      LieRing.ellisWiegoldJacobiTerm (by omega : 1 ≤ k + 1)
          (fun i ↦ lowerCentralLieOf E 0 (hFE.gradedSymbol 0 ⟨y i, by simp⟩)) j =
        lowerCentralLieOf E (k + 1) (hFE.gradedSymbol (k + 1) ⟨(zTerm j : E), hterm_mem j⟩) := by
    rw [LieRing.ellisWiegoldJacobiTerm_def, lowerCentralLieOf_ellisWiegoldLeftComm]
    change ⁅lowerCentralLieOf E ((k + 1) - 1) (hFE.gradedSymbol ((k + 1) - 1) _),
      lowerCentralLieOf E 0 (hFE.gradedSymbol 0 _)⁆ = _
    rw [lowerCentralLieOf_lie, lowerCentralLieOf_congr (by omega : ((k + 1) - 1) + 0 + 1 = k + 1),
      hFE.gradedPieceCongr_gradedSymbol]
  simp_rw [hjac_term, ← map_sum] at hjac
  have hsum : ∀ s : Finset (Fin (k + 2)),
      ∃ hm : ((∏ j ∈ s, zTerm j : ↥p.ker) : E) ∈ (⊤ : Subgroup E).lowerCentralSeries (k + 1),
        (∑ j ∈ s, hFE.gradedSymbol (k + 1) ⟨(zTerm j : E), hterm_mem j⟩) =
          hFE.gradedSymbol (k + 1) ⟨_, hm⟩ :=
    Finset.induction ⟨by simp, by
        rw [Finset.sum_empty, ← hFE.gradedSymbol_one (k + 1)]
        exact congrArg _ (Subtype.ext (by simp))⟩ fun a s has ⟨hm, ih'⟩ ↦
      ⟨by rw [Finset.prod_insert has, Subgroup.coe_mul]; exact mul_mem (hterm_mem a) hm, by
        rw [Finset.sum_insert has, ih', ← hFE.gradedSymbol_mul]
        exact congrArg _ (Subtype.ext (by simp only [Finset.prod_insert has, Subgroup.coe_mul]))⟩
  obtain ⟨_, hsum_univ⟩ := hsum Finset.univ
  rw [hsum_univ] at hjac
  have hprod1 : (∏ j : Fin (k + 2), zTerm j) = 1 := Subtype.ext <| by
    have hm := (hFE.gradedSymbol_eq_zero_iff (k + 1) _).mp
      (lowerCentralLieOf_injective E (k + 1) (hjac.trans (map_zero _).symm))
    rwa [hE_bot, Subgroup.mem_bot] at hm
  rw [hprod1] at hτ_prod
  exact Multiplicative.ofAdd.injective (hinj (hτ_prod.trans (map_one _).symm))

end GaneaDescent

/-! ## 3. Ellis–Wiegold's Inequality and Non-Vacuity Witnesses -/

section EllisWiegoldInequality

private theorem finite_tensorProduct (M N : Type*) [AddCommGroup M] [AddCommGroup N]
    [Finite M] [Finite N] : Finite (M ⊗[ℤ] N) := by
  classical
  let _ := Fintype.ofFinite (M × N)
  let m : ℕ := Nat.card M
  have hm_pos : 0 < m := Nat.card_pos
  have hm_tmul (a : M) (b : N) : m • (a ⊗ₜ[ℤ] b) = 0 := by
    change m • ((TensorProduct.mk ℤ M N).flip b a) = 0
    rw [← map_nsmul, addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard a), map_zero]
  let f : (M × N → Fin m) → (M ⊗[ℤ] N) := fun c ↦ ∑ p : M × N, (c p : ℕ) • (p.1 ⊗ₜ[ℤ] p.2)
  refine Finite.of_surjective f fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    by_cases hm1 : m = 1
    · have _ : Subsingleton M := Finite.card_le_one_iff_subsingleton.mp hm1.le
      exact ⟨fun _ ↦ ⟨0, hm_pos⟩, by simp [f, Subsingleton.elim a 0, TensorProduct.zero_tmul]⟩
    · exact ⟨fun p ↦ if p = (a, b) then ⟨1, lt_of_le_of_ne hm_pos (Ne.symm hm1)⟩
        else ⟨0, hm_pos⟩, by dsimp only [f]; rw [Finset.sum_eq_single (a, b)] <;> simp_all⟩
  | add _ _ hx hy =>
    obtain ⟨cx, rfl⟩ := hx; obtain ⟨cy, rfl⟩ := hy
    refine ⟨fun p ↦ ⟨((cx p : ℕ) + (cy p : ℕ)) % m, Nat.mod_lt _ hm_pos⟩, ?_⟩
    dsimp only [f]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hmul0 : (m * (((cx p : ℕ) + (cy p : ℕ)) / m)) • (p.1 ⊗ₜ[ℤ] p.2) = 0 := by
      rw [mul_comm, mul_nsmul', hm_tmul, smul_zero]
    rw [← add_zero (((((cx p : ℕ) + (cy p : ℕ)) % m)) • (p.1 ⊗ₜ[ℤ] p.2)), ← hmul0,
      ← add_nsmul, Nat.mod_add_div, add_nsmul]

private theorem natCard_lcFactor_mul_succ (G : Type*) [Group G] (k : ℕ) :
    Nat.card (LCFactor G k) * Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries (k + 1)) =
      Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries k) := by
  let _ := (isStronglyCentralFiltration_lowerCentralSeries (G := G)).normal_subgroupOf_succ k
  have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
      ((⊤ : Subgroup G).lowerCentralSeries k))
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
    ((⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ k))).toEquiv,
    ← Nat.card_congr Additive.toMul] at hcard; exact hcard.symm

private theorem prod_natCard_lcFactor_mul_eq (G : Type*) [Group G] [Finite G] :
    ∀ m : ℕ, 1 ≤ m →
      (∏ k ∈ Finset.Ico 1 m, Nat.card (LCFactor G k)) *
          Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries m) =
        Nat.card ↥(commutator G)
  | 0, hm => by omega
  | 1, _ => by simp only [Finset.Ico_self, Finset.prod_empty, one_mul, top_lowerCentralSeries_one]
  | m + 2, _ => by
    have hm : 1 ≤ m + 1 := by omega
    rw [Finset.prod_Ico_succ_top hm, mul_assoc, natCard_lcFactor_mul_succ,
      prod_natCard_lcFactor_mul_eq G (m + 1) hm]

private noncomputable def ewRangeCard (G : Type*) [Group G] (k : ℕ) : ℕ :=
  if hk : 1 ≤ k then Nat.card ↥(LinearMap.range (ellisWiegoldMap G k hk)) else 1

private lemma prod_ewRangeCard_eq (G : Type*) [Group G] (m : ℕ) :
    (∏ k ∈ (Finset.Ico 1 m).attach,
        Nat.card ↥(LinearMap.range (ellisWiegoldMap G k.1 (Finset.mem_Ico.mp k.2).1))) =
      ∏ k ∈ Finset.Ico 1 m, ewRangeCard G k := by
  rw [← Finset.prod_attach (Finset.Ico 1 m) (ewRangeCard G)]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [ewRangeCard, dite_eq_left (Finset.mem_Ico.mp k.2).1]

private theorem natCard_schurMultiplier_quotient_lowerCentralSeries_le
    (G : Type*) [Group G] [Finite G] :
    ∀ m : ℕ, 1 ≤ m →
      Nat.card (SchurMultiplier (G ⧸ (⊤ : Subgroup G).lowerCentralSeries m)) *
          (∏ k ∈ Finset.Ico 1 m, Nat.card (LCFactor G k)) *
          (∏ k ∈ Finset.Ico 1 m, ewRangeCard G k) ≤
        Nat.card (SchurMultiplier (Group.Abelianization G)) *
          ∏ k ∈ Finset.Ico 1 m, Nat.card (LCFactor G k ⊗[ℤ] QbarAb G)
  | 0, hm => by omega
  | 1, _ => by
    have e := QuotientGroup.quotientMulEquivOfEq (top_lowerCentralSeries_one (G := G))
    simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
    exact (Nat.card_congr (SchurMultiplier.congr e).toEquiv).le
  | m + 2, _ => by
    have hm : 1 ≤ m + 1 := by omega
    let k := m + 1
    let H := G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1)
    let Z := lcFactorSubgroup G k
    have hZ := lcFactorSubgroup_le_center G k
    have hZ_comm : Z ⊓ _root_.commutator H = Z := inf_eq_left.mpr (by
      change lcFactorSubgroup G k ≤ _root_.commutator H
      rw [lcFactorSubgroup_def, ← map_commutator_of_surjective (QuotientGroup.mk'_surjective _),
        ← top_lowerCentralSeries_one]
      exact Subgroup.map_mono ((⊤ : Subgroup G).lowerCentralSeries_antitone hm))
    have hquot : (H ⧸ Z) ≃* (G ⧸ (⊤ : Subgroup G).lowerCentralSeries k) :=
      QuotientGroup.quotientQuotientEquivQuotient ((⊤ : Subgroup G).lowerCentralSeries (k + 1))
        ((⊤ : Subgroup G).lowerCentralSeries k)
        ((⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ k))
    have hZ_card : Nat.card ↥Z = Nat.card (LCFactor G k) := by
      rw [Nat.card_congr Additive.ofMul, ← Nat.card_congr (lcFactorEquiv G k).toEquiv]
    have _ : Finite (LCFactor G k) :=
      Finite.of_equiv ↥Z (Equiv.trans Additive.ofMul (lcFactorEquiv G k).symm.toEquiv)
    have _ : Finite (QbarAb G) := Finite.of_surjective
      (fun g : G ↦ (Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk g)) : QbarAb G))
      fun y ↦ by
        obtain ⟨q, hq⟩ := QuotientGroup.mk'_surjective _ y.toMul
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨g, Additive.toMul.injective hq⟩
    have _ : Finite (LCFactor G k ⊗[ℤ] QbarAb G) := finite_tensorProduct _ _
    have hfit := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      (ellisWiegoldGaneaMap G k hm).toAddMonoidHom.ker
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange
      (ellisWiegoldGaneaMap G k hm).toAddMonoidHom).toEquiv] at hfit
    have hle_ker : LinearMap.range (ellisWiegoldMap G k hm) ≤
        LinearMap.ker (ellisWiegoldGaneaMap G k hm) := by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply,
        ellisWiegoldGaneaMap_comp_ellisWiegoldMap_eq_zero, LinearMap.zero_apply]
    have hprod_ten : Nat.card ↥(LinearMap.range (ganeaMap hZ)) *
          Nat.card ↥(LinearMap.range (ellisWiegoldMap G k hm)) ≤
        Nat.card (LCFactor G k ⊗[ℤ] QbarAb G) := by
      rw [← range_ellisWiegoldGaneaMap_eq G k hm, hfit]
      exact Nat.mul_le_mul_left _
        (Nat.card_le_card_of_injective _ (Submodule.inclusion_injective hle_ker))
    have hstep : Nat.card (SchurMultiplier H) * Nat.card (LCFactor G k) * ewRangeCard G k ≤
        Nat.card (SchurMultiplier (G ⧸ (⊤ : Subgroup G).lowerCentralSeries k)) *
          Nat.card (LCFactor G k ⊗[ℤ] QbarAb G) := by
      rw [ewRangeCard, dite_eq_left hm, ← hZ_card, ← hZ_comm,
        card_schurMultiplier_mul_card_inf_commutator hZ,
        Nat.card_congr (SchurMultiplier.congr hquot).toEquiv, mul_assoc]
      exact Nat.mul_le_mul_left _ hprod_ten
    have ih := natCard_schurMultiplier_quotient_lowerCentralSeries_le G k hm
    rw [Finset.prod_Ico_succ_top hm, Finset.prod_Ico_succ_top hm, Finset.prod_Ico_succ_top hm]
    let P := (∏ i ∈ Finset.Ico 1 k, Nat.card (LCFactor G i)) *
      ∏ i ∈ Finset.Ico 1 k, ewRangeCard G i
    calc _ ≤ (Nat.card (SchurMultiplier (G ⧸ (⊤ : Subgroup G).lowerCentralSeries k)) *
          Nat.card (LCFactor G k ⊗[ℤ] QbarAb G)) * P := by
          simpa only [P, mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul_right P hstep
      _ ≤ _ := by
          simpa only [P, mul_assoc, mul_left_comm, mul_comm] using
            Nat.mul_le_mul_right (Nat.card (LCFactor G k ⊗[ℤ] QbarAb G)) ih

private lemma subsingleton_schurMultiplier (H : Type*) [Group H] [Subsingleton H] :
    Subsingleton (SchurMultiplier H) := ⟨fun x y ↦ by
  have hx := SchurMultiplier.nsmul_card_eq_zero x; have hy := SchurMultiplier.nsmul_card_eq_zero y
  rw [Nat.card_unique, one_smul] at hx hy; exact hx.trans hy.symm⟩

/-- **Ellis–Wiegold Inequality**: for any finite nilpotent group `G` of nilpotency class
`c = Group.nilpotencyClass G`,
$|M(G)| \cdot |[G, G]| \cdot \prod_{k=1}^{c-1} |\mathrm{im}(\varepsilon_k)| \le
|M(G^{\mathrm{ab}})| \cdot \prod_{k=1}^{c-1}
|(\gamma_k(G)/\gamma_{k+1}(G)) \otimes_{\mathbb{Z}} (G/Z(G))^{\mathrm{ab}}|$. -/
theorem natCard_schurMultiplier_mul_card_commutator_mul_prod_le
    (G : Type*) [Group G] [Finite G] [IsNilpotent G] :
    Nat.card (SchurMultiplier G) * Nat.card ↥(commutator G) *
        ∏ k ∈ (Finset.Ico 1 (nilpotencyClass G)).attach,
          Nat.card ↥(LinearMap.range (ellisWiegoldMap G k.1 (Finset.mem_Ico.mp k.2).1)) ≤
      Nat.card (SchurMultiplier (Group.Abelianization G)) *
        ∏ k ∈ Finset.Ico 1 (nilpotencyClass G), Nat.card (LCFactor G k ⊗[ℤ] QbarAb G) := by
  rw [prod_ewRangeCard_eq]
  by_cases hc0 : nilpotencyClass G = 0
  · have _ := nilpotencyClass_zero_iff_subsingleton.mp hc0
    have _ : Subsingleton (Group.Abelianization G) :=
      QuotientGroup.subsingleton_iff.mpr (Subsingleton.elim _ _)
    have _ := subsingleton_schurMultiplier G
    have _ := subsingleton_schurMultiplier (Group.Abelianization G)
    rw [hc0]; simp [Nat.card_unique]
  · have hc_pos : 1 ≤ nilpotencyClass G := Nat.pos_of_ne_zero hc0
    have hle := natCard_schurMultiplier_quotient_lowerCentralSeries_le G (nilpotencyClass G) hc_pos
    have hG_iso : (G ⧸ (⊤ : Subgroup G).lowerCentralSeries (nilpotencyClass G)) ≃* G :=
      (QuotientGroup.quotientMulEquivOfEq lowerCentralSeries_nilpotencyClass).trans
        QuotientGroup.quotientBot
    have hp := prod_natCard_lcFactor_mul_eq G (nilpotencyClass G) hc_pos
    rw [lowerCentralSeries_nilpotencyClass, Subgroup.card_bot, mul_one] at hp
    rwa [Nat.card_congr (SchurMultiplier.congr hG_iso).toEquiv, hp] at hle

/-- Class-$2$ specialization of `natCard_schurMultiplier_mul_card_commutator_mul_prod_le`
expressed via `ellisWiegoldMapTwo G`. -/
theorem natCard_schurMultiplier_mul_card_commutator_mul_range_le_of_nilpotencyClass_eq_two
    (G : Type*) [Group G] [Finite G] [IsNilpotent G] (hc : nilpotencyClass G = 2) :
    Nat.card (SchurMultiplier G) * Nat.card ↥(commutator G) *
        Nat.card ↥(LinearMap.range (ellisWiegoldMapTwo G)) ≤
      Nat.card (SchurMultiplier (Group.Abelianization G)) *
        Nat.card (LCFactor G 1 ⊗[ℤ] QbarAb G) := by
  have h := natCard_schurMultiplier_mul_card_commutator_mul_prod_le G
  rw [prod_ewRangeCard_eq, hc, show Finset.Ico 1 2 = {1} by decide, Finset.prod_singleton,
    Finset.prod_singleton, ewRangeCard, dite_eq_left le_rfl, ← range_ellisWiegoldMapTwo_eq] at h
  exact h

/-- For groups of nilpotency class at most $1$ (abelian groups), equality holds with
`|M(G)| = |M(Gᵃᵇ)|`. -/
theorem natCard_schurMultiplier_eq_abelianization_of_nilpotencyClass_le_one
    (G : Type*) [Group G] [IsNilpotent G] (hc : nilpotencyClass G ≤ 1) :
    Nat.card (SchurMultiplier G) = Nat.card (SchurMultiplier (Group.Abelianization G)) := by
  have _ : IsMulCommutative G := IsNilpotent.nilpotencyClass_le_one_iff.mp hc
  have e : G ≃* Group.Abelianization G := QuotientGroup.quotientBot.symm.trans
    (QuotientGroup.quotientMulEquivOfEq (commutator_eq_bot G).symm)
  exact Nat.card_congr (SchurMultiplier.congr e).toEquiv

end EllisWiegoldInequality

/-! ## 4. Non-Vacuity and Nontriviality Witnesses -/

section Witnesses

private lemma dihedralFour_nilpotencyClass_eq_two :
    IsNilpotent (DihedralGroup 4) ∧ nilpotencyClass (DihedralGroup 4) = 2 :=
  let _ : IsNilpotent (DihedralGroup 4) :=
    nilpotent_iff_lowerCentralSeries.mpr ⟨2, DihedralGroup.lowerCentralSeries_two_four_eq_bot⟩
  ⟨inferInstance, by
    have hle2 := lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp
      DihedralGroup.lowerCentralSeries_two_four_eq_bot
    have hne1 : ¬ nilpotencyClass (DihedralGroup 4) ≤ 1 := fun h ↦
      DihedralGroup.lowerCentralSeries_one_four_ne_bot
        (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr h)
    omega⟩

private lemma dihedralFour_commutator_le_zpowers :
    commutator (DihedralGroup 4) ≤ Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4)) := by
  have hcomm : ∀ a b : DihedralGroup 4, ⁅a, b⁆ = 1 ∨ ⁅a, b⁆ = DihedralGroup.r 2 := by decide
  rw [_root_.commutator_def, Subgroup.commutator_le]; intro a _ b _
  rcases hcomm a b with h1 | h2 <;> [rw [h1]; rw [h2]] <;>
    [exact one_mem _; exact Subgroup.mem_zpowers _]

/-- Active class-$2$ witness on `DihedralGroup 4` (`|D_4| = 8`, nilpotency class `2`,
`|[D_4, D_4]| = 2`). -/
theorem dihedralFour_ellisWiegold_witness :
    Nontrivial (DihedralGroup 4) ∧ IsNilpotent (DihedralGroup 4) ∧
      nilpotencyClass (DihedralGroup 4) = 2 ∧
      Nat.card ↥(commutator (DihedralGroup 4)) = 2 ∧
      Nat.card (SchurMultiplier (DihedralGroup 4)) * 2 *
          Nat.card ↥(LinearMap.range (ellisWiegoldMapTwo (DihedralGroup 4))) ≤
        Nat.card (SchurMultiplier (Group.Abelianization (DihedralGroup 4))) *
          Nat.card (LCFactor (DihedralGroup 4) 1 ⊗[ℤ] QbarAb (DihedralGroup 4)) := by
  obtain ⟨hnilp, hc2⟩ := dihedralFour_nilpotencyClass_eq_two
  have hge : Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4)) ≤ commutator (DihedralGroup 4) := by
    rw [Subgroup.zpowers_le, ← top_lowerCentralSeries_one]
    exact DihedralGroup.r_two_mem_lowerCentralSeries_one_four
  have hord : orderOf (DihedralGroup.r (2 : ZMod 4)) = 2 := by
    rw [orderOf_eq_iff (by decide)]; constructor <;> decide
  have hcomm_card : Nat.card ↥(commutator (DihedralGroup 4)) = 2 := by
    rw [le_antisymm dihedralFour_commutator_le_zpowers hge, Nat.card_zpowers, hord]
  have hineq := natCard_schurMultiplier_mul_card_commutator_mul_range_le_of_nilpotencyClass_eq_two
    (DihedralGroup 4) hc2
  rw [hcomm_card] at hineq; exact ⟨⟨DihedralGroup.r 1, 1, by decide⟩, hnilp, hc2, hcomm_card, hineq⟩

/-- Nontriviality witness for `ellisWiegoldMapTwo` on `DihedralGroup 4 × DihedralGroup 4`
(nilpotent of class `2` with `ellisWiegoldMapTwo ≠ 0`). -/
theorem dihedralFourProd_ellisWiegoldMapTwo_ne_zero :
    let G := DihedralGroup 4 × DihedralGroup 4
    Nontrivial G ∧ IsNilpotent G ∧ nilpotencyClass G = 2 ∧ ellisWiegoldMapTwo G ≠ 0 := by
  let G := DihedralGroup 4 × DihedralGroup 4
  have _ : IsNilpotent (DihedralGroup 4) := dihedralFour_nilpotencyClass_eq_two.1
  have hcG : nilpotencyClass G = 2 := by
    rw [nilpotencyClass_prod, dihedralFour_nilpotencyClass_eq_two.2, max_self]
  let hF := isStronglyCentralFiltration_lowerCentralSeries (G := G)
  let x₀ : G := (DihedralGroup.sr 0, 1); let x₁ : G := (DihedralGroup.r 1, 1)
  let x₂ : G := (1, DihedralGroup.r 1)
  let e : (G ⧸ (⊤ : Subgroup G).lowerCentralSeries 2) ≃* G :=
    (QuotientGroup.quotientMulEquivOfEq
      (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hcG.le)).trans QuotientGroup.quotientBot
  let p₁ : Additive ↥(lcFactorSubgroup G 1) →+ ZMod 2 :=
    { toFun := fun g ↦ if (e g.toMul.1).1 = 1 then 0 else 1
      map_zero' := by rw [toMul_zero, OneMemClass.coe_one, map_one, Prod.fst_one]; simp
      map_add' := fun a b ↦ by
        have hcomm_fst : ∀ u ∈ commutator G, u.1 = 1 ∨ u.1 = DihedralGroup.r 2 := fun u hu ↦ by
          let fstH := MonoidHom.fst (DihedralGroup 4) (DihedralGroup 4)
          have hm : fstH u ∈ commutator (DihedralGroup 4) := by
            rw [← map_commutator_of_surjective
              (show Function.Surjective fstH from fun x ↦ ⟨(x, 1), rfl⟩)]
            exact Subgroup.mem_map_of_mem fstH hu
          obtain ⟨n, hn⟩ := dihedralFour_commutator_le_zpowers hm
          dsimp only at hn; change fstH u = 1 ∨ fstH u = DihedralGroup.r 2
          rw [← hn, ← Int.emod_add_mul_ediv n 2, zpow_add, zpow_mul,
            show (DihedralGroup.r (2 : ZMod 4)) ^ (2 : ℤ) = 1 by decide, one_zpow, mul_one]
          rcases Int.emod_two_eq_zero_or_one n with h0 | h1 <;> [rw [h0]; rw [h1]] <;> decide
        have hmem (x : ↥(lcFactorSubgroup G 1)) : e x.1 ∈ commutator G := by
          obtain ⟨z, hz, hzx⟩ := x.2
          rw [show e x.1 = z by rw [← hzx]; rfl]; exact top_lowerCentralSeries_one (G := G) ▸ hz
        have hr2 : DihedralGroup.r (2 : ZMod 4) * DihedralGroup.r 2 = 1 := by decide
        have hr2ne : DihedralGroup.r (2 : ZMod 4) ≠ 1 := by decide
        rw [toMul_add, Subgroup.coe_mul, map_mul, Prod.fst_mul]
        rcases hcomm_fst _ (hmem a.toMul) with ha | ha <;>
          rcases hcomm_fst _ (hmem b.toMul) with hb | hb <;>
          simp only [ha, hb, mul_one, one_mul, hr2, hr2ne, ↓reduceIte, add_zero, zero_add]; decide }
  let φ_L : LCFactor G 1 →ₗ[ℤ] ZMod 2 := p₁.toIntLinearMap.comp (lcFactorEquiv G 1).toLinearMap
  let p₂ : G →* Multiplicative (ZMod 2) :=
    (AddMonoidHom.fst (ZMod 2) (ZMod 2)).toMultiplicative.comp
      (DihedralGroup.toKleinFourHom.comp (MonoidHom.snd _ _))
  have hp₂_Z : Subgroup.center G ≤ p₂.ker := fun z hz ↦ by
    have hz2 : z.2 ∈ Subgroup.center (DihedralGroup 4) := Subgroup.mem_center_iff.mpr fun b ↦
      congrArg Prod.snd (Subgroup.mem_center_iff.mp hz (1, b))
    rw [DihedralGroup.center_four_eq_ker_toKleinFourHom, MonoidHom.mem_ker] at hz2
    change Multiplicative.ofAdd (Multiplicative.toAdd (DihedralGroup.toKleinFourHom z.2)).1 = 1
    rw [hz2]; rfl
  let φ_R : QbarAb G →ₗ[ℤ] ZMod 2 :=
    (Group.Abelianization.lift (QuotientGroup.lift _ p₂ hp₂_Z)).toAdditive.toIntLinearMap
  let eval : (LCFactor G 1 ⊗[ℤ] QbarAb G) →ₗ[ℤ] ZMod 2 := TensorProduct.lift
    { toFun := fun u ↦ φ_L u • φ_R
      map_add' := fun _ _ ↦ by ext; simp [add_smul]
      map_smul' := fun _ _ ↦ by ext; simp [mul_smul] }
  have hval : eval (ellisWiegoldMapTwo G
      (((Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk x₀)) : QbarAb G) ⊗ₜ[ℤ]
        Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk x₁))) ⊗ₜ[ℤ]
        Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk x₂)))) = 1 := by
    rw [ellisWiegoldMapTwo_tmul_of]
    have h12 : (⟨⁅x₁, x₂⁆, top_lowerCentralSeries_one (G := G) ▸
        commutator_mem_commutator (mem_top x₁) (mem_top x₂)⟩ :
        ↥((⊤ : Subgroup G).lowerCentralSeries 1)) = 1 := Subtype.ext (by dsimp [x₁, x₂]; decide)
    have h20 : (⟨⁅x₂, x₀⁆, top_lowerCentralSeries_one (G := G) ▸
        commutator_mem_commutator (mem_top x₂) (mem_top x₀)⟩ :
        ↥((⊤ : Subgroup G).lowerCentralSeries 1)) = 1 := Subtype.ext (by dsimp [x₂, x₀]; decide)
    rw [h12, h20, hF.gradedSymbol_one, TensorProduct.zero_tmul, TensorProduct.zero_tmul,
      add_zero, add_zero]
    change φ_L (hF.gradedSymbol 1 ⟨⁅x₀, x₁⁆, _⟩) •
        φ_R (Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk x₂))) = 1
    have hL : φ_L (hF.gradedSymbol 1 ⟨⁅x₀, x₁⁆, top_lowerCentralSeries_one (G := G) ▸
        commutator_mem_commutator (mem_top _) (mem_top _)⟩) = 1 := by
      change p₁ (lcFactorEquiv G 1 (hF.gradedSymbol 1 _)) = 1; rw [lcFactorEquiv_gradedSymbol]
      change (if (e (QuotientGroup.mk ⁅x₀, x₁⁆)).1 = 1 then (0 : ZMod 2) else 1) = 1
      rw [show e (QuotientGroup.mk ⁅x₀, x₁⁆) = (DihedralGroup.r 2, 1) by
        change ⁅x₀, x₁⁆ = _; dsimp [x₀, x₁]; decide]
      simp [show DihedralGroup.r (2 : ZMod 4) ≠ 1 by decide]
    have hR : φ_R (Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk x₂))) = 1 := by
      change (Multiplicative.toAdd (DihedralGroup.toKleinFourHom (DihedralGroup.r 1))).1 = 1
      rw [DihedralGroup.toKleinFourHom_r]; decide
    rw [hL, hR]; decide
  refine ⟨⟨(DihedralGroup.r 1, 1), (1, 1), by decide⟩, inferInstance, hcG, fun h0 ↦ ?_⟩
  rw [h0, LinearMap.zero_apply, map_zero] at hval; exact (by decide : (0 : ZMod 2) ≠ 1) hval

/-- Abelian nontrivial equality witness on `Multiplicative (ZMod 2)` (`c = 1`). -/
theorem zmodTwo_ellisWiegold_equality_witness :
    Nontrivial (Multiplicative (ZMod 2)) ∧ IsNilpotent (Multiplicative (ZMod 2)) ∧
      nilpotencyClass (Multiplicative (ZMod 2)) = 1 ∧
      Nat.card (SchurMultiplier (Multiplicative (ZMod 2))) =
        Nat.card (SchurMultiplier (Group.Abelianization (Multiplicative (ZMod 2)))) :=
  ⟨⟨Multiplicative.ofAdd 1, 1, by decide⟩, inferInstance, by
    have hle := CommGroup.nilpotencyClass_le_one (G := Multiplicative (ZMod 2))
    have hne0 : nilpotencyClass (Multiplicative (ZMod 2)) ≠ 0 :=
      fun h0 ↦ not_subsingleton _ (nilpotencyClass_zero_iff_subsingleton.mp h0)
    omega,
    natCard_schurMultiplier_eq_abelianization_of_nilpotencyClass_le_one _
      CommGroup.nilpotencyClass_le_one⟩

end Witnesses
end Group

end
