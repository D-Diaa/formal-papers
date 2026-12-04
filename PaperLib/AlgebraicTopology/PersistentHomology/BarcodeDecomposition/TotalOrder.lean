/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.PersistentHomology.BarcodeDecomposition.Basic

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import PaperLib.AlgebraicTopology.PersistentHomology.BarcodeDecomposition.Theorem

/-!
# Botnan–Crawley-Boevey Barcode Decomposition over Arbitrary Total Orders

Proves the Botnan–Crawley-Boevey theorem that every pointwise finite-dimensional persistence
module indexed by an arbitrary totally ordered set `(R, ≤)` decomposes as an indexed direct sum
of interval persistence modules under standard Lean axioms, removing the order-embedding
hypothesis `R ↪o ℝ` of `BarcodeDecomposition.Theorem`. Also establishes concrete vanishing and
dimension-sum identities for half-open intervals `[b, d)` in `ℕ`-indexed persistence modules,
along with uniqueness up to reordering of interval decompositions.

## Main results

- `CategoryTheory.Preorder.exists_iso_directSum_intervalModule`: Botnan–Crawley-Boevey
  interval decomposition theorem over an arbitrary linearly ordered set `R : Type u`.
- `CategoryTheory.Preorder.intervalMultiplicity_Ico_eq_zero_of_injective_zero`,
  `CategoryTheory.Preorder.intervalMultiplicity_Ico_eq_zero_of_isIso_zero`,
  `CategoryTheory.Preorder.intervalMultiplicity_Ico_eq_zero_of_surjective_zero`,
  `CategoryTheory.Preorder.intervalMultiplicity_Ico_eq_zero_of_subsingleton`: vanishing
  criteria for half-open interval multiplicities `[b, d)` in `ℕ`-indexed persistence modules.
- `CategoryTheory.Preorder.finrank_obj_zero_eq_sum_intervalMultiplicity_Ico`:
  dimension-sum identity at `0` for eventually zero `ℕ`-indexed persistence modules.
- `CategoryTheory.Preorder.intervalMultiplicity_Ico_congr_iso`: isomorphism invariance of
  half-open interval multiplicities.
- `CategoryTheory.Preorder.equiv_of_iso_directSum_intervalModule`: uniqueness up to
  reordering of interval-module decompositions over an arbitrary linear order.

## References

* M. B. Botnan and W. Crawley-Boevey, *Decomposition of persistence modules*, Proc. Amer. Math.
  Soc. 148 (2020), 4581–4596.
* W. Crawley-Boevey, *Decomposition of pointwise finite-dimensional persistence modules*,
  J. Algebra Appl. 14 (2015), 1550066, doi:10.1142/s0219498815500668.
* S. Y. Oudot, *Persistence Theory: From Quiver Representations to Data Analysis*, Math. Surveys
  Monogr. 209, Amer. Math. Soc., 2015, doi:10.1090/surv/209.
* G. Azumaya, *Corrections and supplementaries to my paper concerning Krull-Remak-Schmidt's
  theorem*, Nagoya Math. J. 1 (1950), 117–124, doi:10.1017/s002776300002290x.
-/

public section

open DirectSum Module Submodule
open PaperLib.CategoryTheory PaperLib.CategoryTheory.Preorder

namespace CategoryTheory.Preorder

universe u

/-! ### Botnan–Crawley-Boevey decomposition over an arbitrary linear order -/

section BotnanCrawleyBoevey

private abbrev twoFlagQuo {k : Type u} [Field k] {W : Type*} [AddCommGroup W] [Module k W]
    {m n : ℕ} (F : Fin (m + 1) →o Submodule k W) (G : Fin (n + 1) →o Submodule k W)
    (i : Fin m) (j : Fin n) : Type _ :=
  ↥(F i.succ ⊓ G j.succ) ⧸
    ((F i.castSucc ⊓ G j.succ) ⊔ (F i.succ ⊓ G j.castSucc)).comap (F i.succ ⊓ G j.succ).subtype

private noncomputable def subquotientOfEq {k : Type u} [Field k] {W : Type*}
    [AddCommGroup W] [Module k W] {A A' B B' : Submodule k W} (hA : A = A') (hB : B = B') :
    (↥A ⧸ B.comap A.subtype) ≃ₗ[k] (↥A' ⧸ B'.comap A'.subtype) := by subst hA hB; exact .refl k _

private lemma subquotientOfEq_mk {k : Type u} [Field k] {W : Type*} [AddCommGroup W] [Module k W]
    {A A' B B' : Submodule k W} (hA : A = A') (hB : B = B') (x : A) :
    subquotientOfEq (k := k) hA hB (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x.1, hA ▸ x.2⟩ := by subst hA hB; rfl

private noncomputable def zassenhausStepEquiv {k : Type u} [Field k] {W : Type*}
    [AddCommGroup W] [Module k W] {m n : ℕ} (F : Fin (m + 1) →o Submodule k W)
    (G : Fin (n + 1) →o Submodule k W) (i : Fin m) (j : Fin n) :
    twoFlagQuo F G i j ≃ₗ[k] ↥(F i.castSucc ⊔ (F i.succ ⊓ G j.succ)) ⧸
      (F i.castSucc ⊔ (F i.succ ⊓ G j.castSucc)).comap
        (F i.castSucc ⊔ (F i.succ ⊓ G j.succ)).subtype := by
  let P := F i.succ ⊓ G j.succ; let Q := F i.castSucc ⊔ (F i.succ ⊓ G j.castSucc)
  have hle₁ : F i.succ ⊓ G j.castSucc ≤ P := inf_le_inf_left _ (G.monotone j.castSucc_le_succ)
  have hsup : P ⊔ Q = F i.castSucc ⊔ (F i.succ ⊓ G j.succ) := by
    rw [show P ⊔ Q = (P ⊔ (F i.succ ⊓ G j.castSucc)) ⊔ F i.castSucc by
      simp only [Q, sup_assoc, sup_comm], sup_of_le_left hle₁, sup_comm]
  have hinf : P ⊓ Q = (F i.castSucc ⊓ G j.succ) ⊔ (F i.succ ⊓ G j.castSucc) := by
    have hle₂ : F i.castSucc ⊓ P = F i.castSucc ⊓ G j.succ := by
      dsimp [P]; rw [← inf_assoc, inf_of_le_left (F.monotone i.castSucc_le_succ)]
    rw [inf_comm, show Q = (F i.succ ⊓ G j.castSucc) ⊔ F i.castSucc from sup_comm _ _,
      sup_inf_assoc_of_le (F i.castSucc) hle₁, hle₂, sup_comm]
  have hcomap : P.comap P.subtype ⊓ Q.comap P.subtype =
      ((F i.castSucc ⊓ G j.succ) ⊔ (F i.succ ⊓ G j.castSucc)).comap P.subtype := by
    rw [← Submodule.comap_inf, hinf]
  exact (Submodule.quotEquivOfEq _ _ hcomap.symm).trans
    ((LinearMap.quotientInfEquivSupQuotient P Q).trans (subquotientOfEq hsup rfl))

private lemma map_homOfLE_comp {R : Type*} [LinearOrder R] {k : Type u} [Ring k]
    (V : Diagram R (ModuleCat.{u} k)) {a b c : R} (hab : a ≤ b) (hbc : b ≤ c) :
    (V.map (homOfLE (hab.trans hbc))).hom =
      (V.map (homOfLE hbc)).hom.comp (V.map (homOfLE hab)).hom := by
  rw [← ModuleCat.hom_comp, ← V.map_comp,
    Subsingleton.elim (homOfLE hab ≫ homOfLE hbc) (homOfLE (hab.trans hbc))]

private lemma range_map_mono {R : Type*} [LinearOrder R] {k : Type u} [Ring k]
    (V : Diagram R (ModuleCat.{u} k)) {s₁ s₂ t : R} (h₁₂ : s₁ ≤ s₂) (h₂t : s₂ ≤ t) :
    LinearMap.range (V.map (homOfLE (h₁₂.trans h₂t))).hom ≤
      LinearMap.range (V.map (homOfLE h₂t)).hom := by
  rintro _ ⟨x, rfl⟩; rw [map_homOfLE_comp V h₁₂ h₂t, LinearMap.comp_apply]; exact ⟨_, rfl⟩

private lemma ker_map_mono {R : Type*} [LinearOrder R] {k : Type u} [Ring k]
    (V : Diagram R (ModuleCat.{u} k)) {t u₁ u₂ : R} (htu : t ≤ u₁) (hu : u₁ ≤ u₂) :
    LinearMap.ker (V.map (homOfLE htu)).hom ≤
      LinearMap.ker (V.map (homOfLE (htu.trans hu))).hom := fun x hx ↦ by
  rw [LinearMap.mem_ker, map_homOfLE_comp V htu hu, LinearMap.comp_apply,
    LinearMap.mem_ker.mp hx, map_zero]

private lemma ker_map_refl_eq_bot {R : Type*} [LinearOrder R] {k : Type u} [Ring k]
    (V : Diagram R (ModuleCat.{u} k)) (t : R) :
    LinearMap.ker (V.map (homOfLE (le_refl t))).hom = ⊥ := by
  rw [Subsingleton.elim (homOfLE (le_refl t)) (𝟙 t), V.map_id, ModuleCat.hom_id, LinearMap.ker_id]

private lemma sum_fin_telescope : ∀ {n : ℕ} (g : Fin n → ℕ) (f : Fin (n + 1) → ℕ),
    (∀ i : Fin n, g i + f i.castSucc = f i.succ) → (∑ i : Fin n, g i) + f 0 = f (Fin.last n)
  | 0, _, _, _ => by simp
  | n + 1, g, f, h => by
    rw [Fin.sum_univ_castSucc, add_right_comm]
    have hrec := sum_fin_telescope (fun i ↦ g i.castSucc) (fun i ↦ f i.castSucc) fun i ↦ by
      simpa using h i.castSucc
    change (∑ i : Fin n, g i.castSucc) + f 0 + g (Fin.last n) = f (Fin.last (n + 1))
    rw [show f 0 = f (0 : Fin (n + 1)).castSucc from rfl, hrec, add_comm]; exact h (Fin.last n)

private lemma sum_finrank_twoFlagQuo_eq_finrank {k : Type u} [Field k] {W : Type*}
    [AddCommGroup W] [Module k W] [Module.Finite k W] {m n : ℕ}
    (F : Fin (m + 1) →o Submodule k W) (G : Fin (n + 1) →o Submodule k W)
    (hF0 : F 0 = ⊥) (hFm : F (Fin.last m) = ⊤) (hG0 : G 0 = ⊥) (hGn : G (Fin.last n) = ⊤) :
    ∑ i : Fin m, ∑ j : Fin n, Module.finrank k (twoFlagQuo F G i j) = Module.finrank k W := by
  have hfin_sub : ∀ (A B : Submodule k W), B ≤ A →
      Module.finrank k (↥A ⧸ B.comap A.subtype) + Module.finrank k B = Module.finrank k A := by
    intro A B hBA; have heq := (Submodule.submoduleOfEquivOfLe hBA).finrank_eq
    change Module.finrank k (B.comap A.subtype) = Module.finrank k B at heq
    rw [← heq]; exact (B.comap A.subtype).finrank_quotient_add_finrank
  have hrow : ∀ i : Fin m, ∑ j : Fin n, Module.finrank k (twoFlagQuo F G i j) +
      Module.finrank k (F i.castSucc) = Module.finrank k (F i.succ) := fun i ↦ by
    let H : Fin (n + 1) → Submodule k W := fun j ↦ F i.castSucc ⊔ (F i.succ ⊓ G j)
    have hH := sum_fin_telescope (fun j ↦ Module.finrank k (twoFlagQuo F G i j))
      (fun j ↦ Module.finrank k (H j)) fun j ↦ by
        rw [(zassenhausStepEquiv F G i j).finrank_eq]
        exact hfin_sub (H j.succ) (H j.castSucc)
          (sup_le_sup_left (inf_le_inf_left _ (G.monotone j.castSucc_le_succ)) _)
    have h0 : Module.finrank k (H 0) = Module.finrank k (F i.castSucc) :=
      congrArg (fun M : Submodule k W ↦ Module.finrank k M) (by simp [H, hG0])
    have hn : Module.finrank k (H (Fin.last n)) = Module.finrank k (F i.succ) :=
      congrArg (fun M : Submodule k W ↦ Module.finrank k M)
        (by simp [H, hGn, sup_of_le_right (F.monotone i.castSucc_le_succ)])
    rwa [h0, hn] at hH
  have hcol := sum_fin_telescope (fun i ↦ ∑ j : Fin n, Module.finrank k (twoFlagQuo F G i j))
    (fun i ↦ Module.finrank k (F i)) hrow
  have h0 : Module.finrank k (F 0) = 0 :=
    (congrArg (fun M : Submodule k W ↦ Module.finrank k M) hF0).trans (by simp)
  have hm : Module.finrank k (F (Fin.last m)) = Module.finrank k W :=
    (congrArg (fun M : Submodule k W ↦ Module.finrank k M) hFm).trans (finrank_top k W)
  rwa [h0, add_zero, hm] at hcol

private noncomputable def basisOfTwoFlags {k : Type u} [Field k] {W : Type*}
    [AddCommGroup W] [Module k W] [Module.Finite k W] {m n : ℕ}
    (F : Fin (m + 1) →o Submodule k W) (G : Fin (n + 1) →o Submodule k W)
    (hF0 : F 0 = ⊥) (hFm : F (Fin.last m) = ⊤) (hG0 : G 0 = ⊥) (hGn : G (Fin.last n) = ⊤)
    (v : ∀ (i : Fin m) (j : Fin n),
      Fin (Module.finrank k (twoFlagQuo F G i j)) → ↥(F i.succ ⊓ G j.succ))
    (hspan : ∀ (i : Fin m) (j : Fin n), Submodule.span k
      (Set.range fun r ↦ (Submodule.Quotient.mk (v i j r) : twoFlagQuo F G i j)) = ⊤) :
    Module.Basis (Σ p : Fin m × Fin n, Fin (Module.finrank k (twoFlagQuo F G p.1 p.2))) k W :=
  let ι := Σ p : Fin m × Fin n, Fin (Module.finrank k (twoFlagQuo F G p.1 p.2))
  let bfun : ι → W := fun p ↦ (v p.1.1 p.1.2 p.2 : W)
  have hrect : ∀ a b : ℕ, (ha : a ≤ m) → (hb : b ≤ n) →
      F ⟨a, Nat.lt_succ_of_le ha⟩ ⊓ G ⟨b, Nat.lt_succ_of_le hb⟩ ≤ Submodule.span k
        {x : W | ∃ (i : Fin m) (j : Fin n) (r : _), i.1 < a ∧ j.1 < b ∧ (v i j r : W) = x} := by
    intro a; induction a with
    | zero => intro b _ _; simp [show (⟨0, Nat.lt_succ_of_le (Nat.zero_le m)⟩ : Fin (m + 1)) = 0
        from rfl, hF0]
    | succ a iha =>
      intro b; induction b with
      | zero => intro _ _; simp [show (⟨0, Nat.lt_succ_of_le (Nat.zero_le n)⟩ : Fin (n + 1)) = 0
          from rfl, hG0]
      | succ b ihb =>
        intro ha hb x hx; let i : Fin m := ⟨a, ha⟩; let j : Fin n := ⟨b, hb⟩
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp
          (by rw [hspan i j]; exact Submodule.mem_top :
            (Submodule.Quotient.mk ⟨x, hx⟩ : twoFlagQuo F G i j) ∈ _)
        let y : ↥(F i.succ ⊓ G j.succ) := ∑ r, c r • v i j r
        have hxy : (Submodule.Quotient.mk (⟨x, hx⟩ - y) : twoFlagQuo F G i j) = 0 := by
          rw [Submodule.Quotient.mk_sub, sub_eq_zero, ← hc]
          simp only [y, ← Submodule.mkQ_apply, map_sum, map_smul]
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
          AddSubgroupClass.coe_sub] at hxy
        obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hxy
        have hu_sp : u ∈ Submodule.span k {z : W | ∃ (i' : Fin m) (j' : Fin n) (r : _),
            i'.1 < a + 1 ∧ j'.1 < b + 1 ∧ (v i' j' r : W) = z} :=
          Submodule.span_mono (fun _ h ↦ by
            obtain ⟨i', j', r, hi', hj', rfl⟩ := h
            exact ⟨i', j', r, Nat.lt_succ_of_lt hi', hj', rfl⟩)
            (iha (b + 1) (Nat.le_of_succ_le ha) hb hu)
        have hw_sp : w ∈ Submodule.span k {z : W | ∃ (i' : Fin m) (j' : Fin n) (r : _),
            i'.1 < a + 1 ∧ j'.1 < b + 1 ∧ (v i' j' r : W) = z} :=
          Submodule.span_mono (fun _ h ↦ by
            obtain ⟨i', j', r, hi', hj', rfl⟩ := h
            exact ⟨i', j', r, hi', Nat.lt_succ_of_lt hj', rfl⟩)
            (ihb ha (Nat.le_of_succ_le hb) hw)
        have hy_sp : (y : W) ∈ Submodule.span k {z : W | ∃ (i' : Fin m) (j' : Fin n) (r : _),
            i'.1 < a + 1 ∧ j'.1 < b + 1 ∧ (v i' j' r : W) = z} := by
          dsimp [y]; push_cast; exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
            (Submodule.subset_span ⟨i, j, r, Nat.lt_succ_self a, Nat.lt_succ_self b, rfl⟩)
        dsimp only at huw; rw [eq_add_of_sub_eq huw.symm]
        exact Submodule.add_mem _ (Submodule.add_mem _ hu_sp hw_sp) hy_sp
  have htop : ⊤ ≤ Submodule.span k (Set.range bfun) := by
    have hmn := hrect m n le_rfl le_rfl
    rw [show (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m from rfl,
      show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl,
      hFm, hGn, top_inf_eq] at hmn
    refine hmn.trans (Submodule.span_mono fun _ h ↦ ?_)
    obtain ⟨i, j, r, _, _, rfl⟩ := h; exact ⟨⟨(i, j), r⟩, rfl⟩
  basisOfTopLeSpanOfCardEqFinrank bfun htop (by
    rw [Fintype.card_sigma, Fintype.sum_prod_type]
    simpa [Fintype.card_fin] using sum_finrank_twoFlagQuo_eq_finrank F G hF0 hFm hG0 hGn)

private lemma exists_flag_of_cutPairs {α : Type*} [LinearOrder α] {k : Type u} [Field k]
    {W : Type*} [AddCommGroup W] [Module k W] [Module.Finite k W] (S : Set α)
    (Aminus Aplus : α → Submodule k W) (hmono : ∀ ⦃x y : α⦄, x < y → Aplus x ≤ Aminus y)
    (hle : ∀ x, Aminus x ≤ Aplus x)
    (hexh : ∀ w : W, w ≠ 0 → ∃ x ∈ S, w ∈ Aplus x ∧ w ∉ Aminus x) :
    ∃ (m : ℕ) (e : Fin m ≃o {x : α | x ∈ S ∧ Aminus x < Aplus x})
      (F : Fin (m + 1) →o Submodule k W), F 0 = ⊥ ∧ F (Fin.last m) = ⊤ ∧
        ∀ i : Fin m, F i.castSucc = Aminus (e i).1 ∧ F i.succ = Aplus (e i).1 := by
  classical
  let J : Set α := {x : α | x ∈ S ∧ Aminus x < Aplus x}
  have hfin_lt : ∀ {A B : Submodule k W}, A < B → Module.finrank k A < Module.finrank k B := by
    intro A B hAB; have hsub := (A.comap B.subtype).finrank_quotient_add_finrank
    have heq : Module.finrank k (A.comap B.subtype) = Module.finrank k A :=
      (Submodule.submoduleOfEquivOfLe hAB.le).finrank_eq
    rw [heq] at hsub; have hex := IsConcreteLE.not_le_iff_exists.mp hAB.not_ge
    have hpos : 0 < Module.finrank k (↥B ⧸ A.comap B.subtype) := by
      rw [Module.finrank_pos_iff]
      refine ⟨Submodule.Quotient.mk ⟨hex.choose, hex.choose_spec.1⟩, 0, fun h ↦ ?_⟩
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype] at h
      exact hex.choose_spec.2 h
    omega
  have hJ_fin : J.Finite := Finite.of_injective
    (fun x : J ↦ (⟨Module.finrank k (Aplus x.1),
      Nat.lt_succ_of_le (Submodule.finrank_le _)⟩ : Fin (Module.finrank k W + 1)))
    (fun x y h ↦ (show StrictMono (fun z : J ↦ Module.finrank k (Aplus z.1)) from
      fun a b hab ↦ lt_of_le_of_lt (Submodule.finrank_mono (hmono hab))
        (hfin_lt b.2.2)).injective (congrArg Fin.val h))
  let Jf : Finset α := hJ_fin.toFinset; let m : ℕ := Jf.card
  let e : Fin m ≃o J := (Jf.orderIsoOfFin rfl).trans
    { toFun := fun x ↦ ⟨x.1, hJ_fin.mem_toFinset.mp x.2⟩
      invFun := fun x ↦ ⟨x.1, hJ_fin.mem_toFinset.mpr x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have hnot_jump : ∀ {U V : Submodule k W}, U ≤ V →
      (∀ x ∈ S, Aminus x < Aplus x → Aplus x ≤ U ∨ V ≤ Aminus x) → U = V := by
    intro U V hUV hsplit; refine le_antisymm hUV fun w hw ↦ ?_; by_contra hwU
    obtain ⟨x, hxS, hwxP, hwxM⟩ := hexh w fun h0 ↦ hwU (h0 ▸ U.zero_mem)
    exact (hsplit x hxS (lt_of_le_of_ne (hle x) fun h ↦ hwxM (h ▸ hwxP))).elim
      (fun h ↦ hwU (h hwxP)) fun h ↦ hwxM (h hw)
  let Ffun : Fin (m + 1) → Submodule k W := fun r ↦
    if hr : r.1 < m then Aminus (e ⟨r.1, hr⟩).1 else ⊤
  have hFmono : Monotone Ffun := fun a b hab ↦ by
    by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
    · simp only [Ffun, ha, hb, dite_true]
      exact (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ le_rfl)
        fun h ↦ (hle _).trans (hmono (e.strictMono h))
    · simp [Ffun, ha, hb]
    · omega
    · simp [Ffun, ha, hb]
  let F : Fin (m + 1) →o Submodule k W := ⟨Ffun, hFmono⟩
  have hA_le_A : ∀ a b : Fin m, a ≤ b → Aplus (e a).1 ≤ Aplus (e b).1 := fun a b hab ↦
    (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hmono (e.strictMono h)).trans (hle _)
  have hA_le_M : ∀ a b : Fin m, a < b → Aplus (e a).1 ≤ Aminus (e b).1 := fun a b hab ↦
    hmono (e.strictMono hab)
  refine ⟨m, e, F, ?_, by simp [F, Ffun], fun i ↦ ⟨by simp [F, Ffun, i.2], ?_⟩⟩
  · change Ffun 0 = ⊥; dsimp only [Ffun]; rw [Fin.val_zero]
    by_cases hm : (0 : ℕ) < m
    · rw [dite_eq_left hm]; refine (hnot_jump bot_le fun x hxS hlt ↦ Or.inr ?_).symm
      let j : Fin m := e.symm ⟨x, hxS, hlt⟩
      have hj : (e j).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxS, hlt⟩)
      rw [← hj]; exact (eq_or_lt_of_le (show (⟨0, hm⟩ : Fin m) ≤ j from
        Fin.le_def.mpr (Nat.zero_le _))).elim (fun heq ↦ heq ▸ le_rfl)
        fun hlt' ↦ (hle _).trans (hA_le_M ⟨0, hm⟩ j hlt')
    · rw [dite_eq_right hm]
      exact (hnot_jump bot_le fun x hxS hlt ↦ (hm (Fin.pos (e.symm ⟨x, hxS, hlt⟩))).elim).symm
  · change Ffun ⟨i.1 + 1, _⟩ = Aplus (e i).1; dsimp only [Ffun]
    by_cases hi : i.1 + 1 < m
    · rw [dite_eq_left hi]
      refine (hnot_jump (hA_le_M i ⟨i.1 + 1, hi⟩ (Nat.lt_succ_self i.1)) fun x hxS hlt ↦ ?_).symm
      let j : Fin m := e.symm ⟨x, hxS, hlt⟩
      have hj : (e j).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxS, hlt⟩)
      rw [← hj]; exact (le_or_gt j i).elim (fun hji ↦ Or.inl (hA_le_A j i hji)) fun hij ↦
        Or.inr ((eq_or_lt_of_le (show ⟨i.1 + 1, hi⟩ ≤ j from hij)).elim
          (fun h ↦ h ▸ le_rfl) fun h ↦ (hle _).trans (hA_le_M ⟨i.1 + 1, hi⟩ j h))
    · rw [dite_eq_right hi]; refine (hnot_jump le_top fun x hxS hlt ↦ Or.inl ?_).symm
      let j : Fin m := e.symm ⟨x, hxS, hlt⟩
      have hj : (e j).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxS, hlt⟩)
      rw [← hj]; exact hA_le_A j i (show j.1 ≤ i.1 by omega)

private lemma exists_cut_im_of_ne_zero {R : Type*} [LinearOrder R] {k : Type u} [Field k]
    (V : Diagram R (ModuleCat.{u} k)) (t : R) {w : V.obj t} (hw : w ≠ 0) :
    ∃ C ≤ LowerSet.Iio t, w ∈ imBelowPlus V C t ∧ w ∉ imBelowMinus V C t := by
  let S : Set (LowerSet R) := {C : LowerSet R | C ≤ LowerSet.Iio t ∧ w ∈ imBelowPlus V C t}
  let C₀ : LowerSet R := sInf S; have hC₀_le : C₀ ≤ LowerSet.Iio t := sInf_le ⟨le_rfl, by simp⟩
  refine ⟨C₀, hC₀_le, ?_, fun hmem ↦ ?_⟩
  · rw [imBelowPlus_def]; refine (Submodule.mem_iInf _).mpr fun s ↦ (Submodule.mem_iInf _).mpr
      fun hs ↦ ?_
    obtain ⟨C, hCS, hsC⟩ : ∃ C ∈ S, s ∉ C := by
      by_contra! hall; exact hs.1 (LowerSet.mem_sInf_iff.mpr hall)
    exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hCS.2 s) ⟨hsC, hs.2⟩
  · by_cases hne : Nonempty {s : R // s ∈ C₀ ∧ s ≤ t}
    · have hdir : Directed (· ≤ ·) fun s : {s : R // s ∈ C₀ ∧ s ≤ t} ↦
          LinearMap.range (V.map (homOfLE s.2.2)).hom := fun ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ ↦
        (le_total s₁ s₂).elim (fun h ↦ ⟨⟨s₂, hs₂⟩, range_map_mono V h hs₂.2, le_rfl⟩)
          (fun h ↦ ⟨⟨s₁, hs₁⟩, le_rfl, range_map_mono V h hs₁.2⟩)
      obtain ⟨⟨s, hsC, _⟩, hws⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp
        (by simpa only [imBelowMinus_def, iSup_subtype'] using hmem)
      have hlt : LowerSet.Iio s < C₀ := lt_of_le_of_ne (fun _ hr ↦ C₀.lower (le_of_lt hr) hsC)
        fun heq ↦ lt_irrefl s (heq ▸ hsC : s ∈ LowerSet.Iio s)
      refine hlt.not_ge (sInf_le ⟨hlt.le.trans hC₀_le, ?_⟩)
      rw [imBelowPlus_def]; exact (Submodule.mem_iInf _).mpr fun r ↦ (Submodule.mem_iInf _).mpr
        fun hr ↦ range_map_mono V (le_of_not_gt (by simpa using hr.1)) hr.2 hws
    · rw [not_nonempty_iff] at hne
      have hbot : imBelowMinus V C₀ t = ⊥ :=
        eq_bot_iff.mpr (iSup₂_le fun s hs ↦ (hne.false ⟨s, hs⟩).elim)
      exact hw ((Submodule.mem_bot k).mp (hbot ▸ hmem))

private lemma exists_cut_ker_of_ne_zero {R : Type*} [LinearOrder R] {k : Type u} [Field k]
    (V : Diagram R (ModuleCat.{u} k)) (t : R) {w : V.obj t} (hw : w ≠ 0) :
    ∃ D ≥ LowerSet.Iic t, w ∈ kerAbovePlus V D t ∧ w ∉ kerAboveMinus V D t := by
  let T : Set (LowerSet R) := {D : LowerSet R | LowerSet.Iic t ≤ D ∧ w ∈ kerAbovePlus V D t}
  let D₀ : LowerSet R := sInf T; have hD₀_ge : LowerSet.Iic t ≤ D₀ := le_sInf fun _ hDT ↦ hDT.1
  refine ⟨D₀, hD₀_ge, ?_, fun hmem ↦ ?_⟩
  · rw [kerAbovePlus_def]; refine (Submodule.mem_iInf _).mpr fun u ↦ (Submodule.mem_iInf _).mpr
      fun hu ↦ ?_
    obtain ⟨D, hDT, huD⟩ : ∃ D ∈ T, u ∉ D := by
      by_contra! hall; exact hu.1 (LowerSet.mem_sInf_iff.mpr hall)
    exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hDT.2 u) ⟨huD, hu.2⟩
  · have hdir : Directed (· ≤ ·) fun u : {u : R // u ∈ D₀ ∧ t ≤ u} ↦
        LinearMap.ker (V.map (homOfLE u.2.2)).hom := fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦
      (le_total u₁ u₂).elim (fun h ↦ ⟨⟨u₂, hu₂⟩, ker_map_mono V hu₁.2 h, le_rfl⟩)
        (fun h ↦ ⟨⟨u₁, hu₁⟩, le_rfl, ker_map_mono V hu₂.2 h⟩)
    have hne : Nonempty {u : R // u ∈ D₀ ∧ t ≤ u} := ⟨⟨t, hD₀_ge (by simp), le_rfl⟩⟩
    obtain ⟨⟨u, huD, htu⟩, hwu⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp
      (by simpa only [kerAboveMinus_def, iSup_subtype'] using hmem)
    have htu_lt : t < u := lt_of_le_of_ne htu fun heq ↦ by
      subst heq; rw [ker_map_refl_eq_bot, Submodule.mem_bot] at hwu; exact hw hwu
    have hlt : LowerSet.Iio u < D₀ := lt_of_le_of_ne (fun _ hr ↦ D₀.lower (le_of_lt hr) huD)
      fun heq ↦ lt_irrefl u (heq ▸ huD : u ∈ LowerSet.Iio u)
    refine hlt.not_ge (sInf_le ⟨fun _ hr ↦ lt_of_le_of_lt hr htu_lt, ?_⟩)
    rw [kerAbovePlus_def]; exact (Submodule.mem_iInf _).mpr fun v ↦ (Submodule.mem_iInf _).mpr
      fun hv ↦ ker_map_mono V htu (le_of_not_gt (by simpa using hv.1)) hwu

private lemma map_eq_zero_of_mem_cutNum_notMem {R : Type*} [LinearOrder R] {k : Type u} [Ring k]
    (V : Diagram R (ModuleCat.{u} k)) {C D : LowerSet R} {t₁ t₂ : R} (ht₁₂ : t₁ ≤ t₂)
    (ht₁ : t₁ ∈ (Cᶜ : Set R) ∩ D) (ht₂ : t₂ ∉ (Cᶜ : Set R) ∩ D) {x : V.obj t₁}
    (hx : x ∈ cutNum V C D t₁) : (V.map (homOfLE ht₁₂)).hom x = 0 := by
  have ht₂D : t₂ ∉ D := fun ht₂D ↦ ht₂ ⟨fun ht₂C ↦ ht₁.1 (C.lower ht₁₂ ht₂C), ht₂D⟩
  exact LinearMap.mem_ker.mp
    ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hx.2 t₂) ⟨ht₂D, ht₁₂⟩)

private lemma exists_coherent_cut_vectors_of_bddAbove {R : Type*} [LinearOrder R] {k : Type u}
    [Field k] (V : Diagram R (ModuleCat.{u} k)) [IsPointwiseFiniteDimensional V]
    (C D : LowerSet R) (t₀ : R) (ht₀ : t₀ ∈ (Cᶜ : Set R) ∩ D)
    {m : ℕ} (v₀ : Fin m → cutNum V C D t₀)
    (hbdd : ∃ M : ℕ, ∀ t ∈ {t : R | t ∈ (Cᶜ : Set R) ∩ D ∧ t ≤ t₀},
      Module.finrank k (cutNum V C D t) ≤ M) :
    ∃ v : ∀ (t : R), Fin m → V.obj t,
      (∀ (t : R), t ∈ (Cᶜ : Set R) ∩ D → ∀ r, v t r ∈ cutNum V C D t) ∧
      (∀ (t : R), t ∉ (Cᶜ : Set R) ∩ D → ∀ r, v t r = 0) ∧
      (∀ r, v t₀ r = (v₀ r).1) ∧
      (∀ ⦃s t : R⦄ (hst : s ≤ t), s ∈ (Cᶜ : Set R) ∩ D → ∀ r,
        (V.map (homOfLE hst)).hom (v s r) = v t r) := by
  classical
  let J : Set R := (Cᶜ : Set R) ∩ D
  let S : Set R := {t : R | t ∈ J ∧ t ≤ t₀}
  let d : R → ℕ := fun t ↦ Module.finrank k (cutNum V C D t)
  let fNum : ∀ {s t : R}, s ∈ J → t ∈ J → s ≤ t → cutNum V C D s →ₗ[k] cutNum V C D t :=
    fun hs ht hst ↦ ((V.map (homOfLE hst)).hom.comp (cutNum V C D _).subtype).codRestrict
      (cutNum V C D _) fun ⟨_, hx⟩ ↦ (map_cutNum_eq V hs ht hst) ▸ Submodule.mem_map_of_mem hx
  have hfNum_surj : ∀ {s t : R} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t),
      Function.Surjective (fNum hs ht hst) := fun hs ht hst ⟨y, hy⟩ ↦ by
    obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp ((map_cutNum_eq V hs ht hst).symm ▸ hy)
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hd_anti : ∀ {s t : R}, s ∈ J → t ∈ J → s ≤ t → d t ≤ d s := fun hs ht hst ↦ by
    dsimp only [d]; rw [← map_cutNum_eq V hs ht hst]; exact Submodule.finrank_map_le _ _
  -- Step 1: Pick `s₀ ∈ S` maximizing `finrank k (cutNum V C D ·)` on `S`.
  obtain ⟨M, hM⟩ := hbdd
  have hE_fin : (d '' S).Finite :=
    (Set.finite_Iic M).subset (fun _ ⟨t, ht, h⟩ ↦ h ▸ hM t ht)
  let E : Finset ℕ := hE_fin.toFinset
  have hE_ne : E.Nonempty := ⟨d t₀, hE_fin.mem_toFinset.mpr ⟨t₀, ⟨ht₀, le_rfl⟩, rfl⟩⟩
  obtain ⟨s₀, hs₀S, hs₀_eq⟩ := hE_fin.mem_toFinset.mp (Finset.max'_mem E hE_ne)
  have hs₀_max : ∀ t ∈ S, d t ≤ d s₀ := fun t ht ↦
    hs₀_eq ▸ Finset.le_max' E (d t) (hE_fin.mem_toFinset.mpr ⟨t, ht, rfl⟩)
  let eIso : ∀ {s : R} (_ : s ∈ S) (_ : s ≤ s₀),
      cutNum V C D s ≃ₗ[k] cutNum V C D s₀ := fun {s} hsS hss₀ ↦
    LinearEquiv.ofBijective (fNum hsS.1 hs₀S.1 hss₀)
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (le_antisymm (hs₀_max s hsS) (hd_anti hsS.1 hs₀S.1 hss₀))).mpr
          (hfNum_surj hsS.1 hs₀S.1 hss₀),
        hfNum_surj hsS.1 hs₀S.1 hss₀⟩
  have heIso_symm_map : ∀ {s : R} (hsS : s ∈ S) (hss₀ : s ≤ s₀) (y : cutNum V C D s₀),
      (V.map (homOfLE hss₀)).hom ((eIso hsS hss₀).symm y).1 = y.1 := fun hsS hss₀ y ↦
    congrArg Subtype.val ((eIso hsS hss₀).apply_symm_apply y)
  -- Step 2: Lift `v₀` to `s₀`, then invert below `s₀` and push forward above `s₀`.
  choose vs₀ hvs₀ using fun r : Fin m ↦ hfNum_surj hs₀S.1 ht₀ hs₀S.2 (v₀ r)
  have hvs₀_val : ∀ r : Fin m, (V.map (homOfLE hs₀S.2)).hom (vs₀ r).1 = (v₀ r).1 := fun r ↦
    congrArg Subtype.val (hvs₀ r)
  let v : ∀ (t : R), Fin m → V.obj t := fun t r ↦
    if ht : t ∈ J then
      if hts₀ : t ≤ s₀ then
        ((eIso ⟨ht, hts₀.trans hs₀S.2⟩ hts₀).symm (vs₀ r)).1
      else (V.map (homOfLE (le_of_not_ge hts₀))).hom (vs₀ r).1
    else 0
  have hv_mem : ∀ (t : R), t ∈ J → ∀ r, v t r ∈ cutNum V C D t := by
    intro t ht r; dsimp [v]; rw [dite_eq_left ht]; split_ifs with hts₀
    · exact ((eIso ⟨ht, hts₀.trans hs₀S.2⟩ hts₀).symm (vs₀ r)).2
    · rw [← map_cutNum_eq V hs₀S.1 ht (le_of_not_ge hts₀)]
      exact Submodule.mem_map_of_mem (vs₀ r).2
  have hv_notMem : ∀ (t : R), t ∉ J → ∀ r, v t r = 0 := fun t ht r ↦ by
    dsimp [v]; rw [dite_eq_right ht]
  have hv_t₀ : ∀ r, v t₀ r = (v₀ r).1 := fun r ↦ by
    dsimp [v]; rw [dite_eq_left ht₀]; split_ifs with ht₀s₀
    · have hmap := heIso_symm_map ⟨ht₀, le_rfl⟩ ht₀s₀ (vs₀ r)
      have h1 : (V.map (homOfLE hs₀S.2)).hom (vs₀ r).1 =
          (V.map (homOfLE (ht₀s₀.trans hs₀S.2))).hom
            ((eIso ⟨ht₀, le_rfl⟩ ht₀s₀).symm (vs₀ r)).1 := by
        rw [map_homOfLE_comp V ht₀s₀ hs₀S.2, LinearMap.comp_apply, hmap]
      rw [hvs₀_val r, show homOfLE (ht₀s₀.trans hs₀S.2) = 𝟙 t₀ from Subsingleton.elim _ _,
        V.map_id, ModuleCat.hom_id, LinearMap.id_apply] at h1
      exact h1.symm
    · exact hvs₀_val r
  have hv_map : ∀ ⦃t₁ t₂ : R⦄ (ht₁₂ : t₁ ≤ t₂), t₁ ∈ J → ∀ r,
      (V.map (homOfLE ht₁₂)).hom (v t₁ r) = v t₂ r := by
    intro t₁ t₂ ht₁₂ ht₁ r; by_cases ht₂ : t₂ ∈ J
    · by_cases ht₂s₀ : t₂ ≤ s₀
      · have ht₁s₀ : t₁ ≤ s₀ := ht₁₂.trans ht₂s₀
        dsimp [v]
        rw [dite_eq_left ht₁, dite_eq_left ht₂, dite_eq_left ht₁s₀, dite_eq_left ht₂s₀]
        let x₁ := (eIso ⟨ht₁, ht₁s₀.trans hs₀S.2⟩ ht₁s₀).symm (vs₀ r)
        let x₂ := (eIso ⟨ht₂, ht₂s₀.trans hs₀S.2⟩ ht₂s₀).symm (vs₀ r)
        change (fNum ht₁ ht₂ ht₁₂ x₁).1 = x₂.1
        refine congrArg Subtype.val ((eIso ⟨ht₂, ht₂s₀.trans hs₀S.2⟩ ht₂s₀).injective
          (Subtype.ext ?_))
        change (V.map (homOfLE ht₂s₀)).hom ((V.map (homOfLE ht₁₂)).hom x₁.1) =
          (V.map (homOfLE ht₂s₀)).hom x₂.1
        rw [← LinearMap.comp_apply, ← map_homOfLE_comp V ht₁₂ ht₂s₀,
          heIso_symm_map ⟨ht₁, ht₁s₀.trans hs₀S.2⟩ ht₁s₀ (vs₀ r),
          heIso_symm_map ⟨ht₂, ht₂s₀.trans hs₀S.2⟩ ht₂s₀ (vs₀ r)]
      · by_cases ht₁s₀ : t₁ ≤ s₀
        · dsimp [v]
          rw [dite_eq_left ht₁, dite_eq_left ht₂, dite_eq_left ht₁s₀, dite_eq_right ht₂s₀]
          rw [show ht₁₂ = ht₁s₀.trans (le_of_not_ge ht₂s₀) from rfl,
            map_homOfLE_comp V ht₁s₀ (le_of_not_ge ht₂s₀), LinearMap.comp_apply,
            heIso_symm_map ⟨ht₁, ht₁s₀.trans hs₀S.2⟩ ht₁s₀ (vs₀ r)]
        · dsimp [v]
          rw [dite_eq_left ht₁, dite_eq_left ht₂, dite_eq_right ht₁s₀, dite_eq_right ht₂s₀,
            ← LinearMap.comp_apply, ← map_homOfLE_comp V (le_of_not_ge ht₁s₀) ht₁₂]
    · rw [hv_notMem t₂ ht₂ r]
      exact map_eq_zero_of_mem_cutNum_notMem V ht₁₂ ht₁ ht₂ (hv_mem t₁ ht₁ r)
  exact ⟨v, hv_mem, hv_notMem, hv_t₀, hv_map⟩

private lemma exists_coherent_cut_vectors_of_unbounded {R : Type*} [LinearOrder R] {k : Type u}
    [Field k] (V : Diagram R (ModuleCat.{u} k)) [IsPointwiseFiniteDimensional V]
    (C D : LowerSet R) (t₀ : R) (ht₀ : t₀ ∈ (Cᶜ : Set R) ∩ D)
    {m : ℕ} (v₀ : Fin m → cutNum V C D t₀)
    (hunbdd : ∀ M : ℕ, ∃ t ∈ {t : R | t ∈ (Cᶜ : Set R) ∩ D ∧ t ≤ t₀},
      M < Module.finrank k (cutNum V C D t)) :
    ∃ v : ∀ (t : R), Fin m → V.obj t,
      (∀ (t : R), t ∈ (Cᶜ : Set R) ∩ D → ∀ r, v t r ∈ cutNum V C D t) ∧
      (∀ (t : R), t ∉ (Cᶜ : Set R) ∩ D → ∀ r, v t r = 0) ∧
      (∀ r, v t₀ r = (v₀ r).1) ∧
      (∀ ⦃s t : R⦄ (hst : s ≤ t), s ∈ (Cᶜ : Set R) ∩ D → ∀ r,
        (V.map (homOfLE hst)).hom (v s r) = v t r) := by
  classical
  let J : Set R := (Cᶜ : Set R) ∩ D
  let S : Set R := {t : R | t ∈ J ∧ t ≤ t₀}
  let d : R → ℕ := fun t ↦ Module.finrank k (cutNum V C D t)
  have hfNum_surj : ∀ {s t : R}, s ∈ J → t ∈ J → ∀ (hst : s ≤ t) (y : cutNum V C D t),
      ∃ x : cutNum V C D s, (V.map (homOfLE hst)).hom x.1 = y.1 :=
    fun hs ht hst ⟨y, hy⟩ ↦ by
      obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp ((map_cutNum_eq V hs ht hst).symm ▸ hy)
      exact ⟨⟨x, hx⟩, hxy⟩
  have hd_anti : ∀ {s t : R}, s ∈ J → t ∈ J → s ≤ t → d t ≤ d s := fun hs ht hst ↦ by
    dsimp only [d]; rw [← map_cutNum_eq V hs ht hst]; exact Submodule.finrank_map_le _ _
  -- Step 1: Build an antitone coinitial sequence `s : ℕ → R` in `S`.
  choose x hxS hxd using hunbdd
  let s : ℕ → R := Nat.rec t₀ (fun n prev ↦ min prev (x n))
  have hs_anti : Antitone s :=
    monotone_nat_of_le_succ (α := Rᵒᵈ) (fun _ ↦ min_le_left _ _)
  have hsS : ∀ n, s n ∈ S := fun n ↦ by
    induction n with
    | zero => exact ⟨ht₀, le_rfl⟩
    | succ n ih => exact min_rec' _ ih (hxS n)
  have hcoinit : ∀ t ∈ S, ∃ n, s n ≤ t := fun t ht ↦ by
    refine ⟨d t + 1, le_of_not_gt fun hgt ↦ ?_⟩
    have h1 : d (s (d t + 1)) ≤ d t := hd_anti ht.1 (hsS (d t + 1)).1 hgt.le
    have h2 : d (x (d t)) ≤ d (s (d t + 1)) :=
      hd_anti (hsS (d t + 1)).1 (hxS (d t)).1 (min_le_right _ _)
    have h3 : d t < d (x (d t)) := hxd (d t)
    omega
  -- Step 2: Pull `v₀` back step-by-step along the surjections `cutNum(s (n + 1)) ↠ cutNum(s n)`.
  have hstep : ∀ n (y : Fin m → cutNum V C D (s n)),
      ∃ z : Fin m → cutNum V C D (s (n + 1)),
        ∀ r, (V.map (homOfLE (hs_anti (Nat.le_succ n)))).hom (z r).1 = (y r).1 := fun n y ↦ by
    choose z hz using fun r ↦ hfNum_surj (hsS (n + 1)).1 (hsS n).1 (hs_anti (Nat.le_succ n)) (y r)
    exact ⟨z, hz⟩
  let seq : ∀ n : ℕ, Fin m → cutNum V C D (s n) :=
    Nat.rec v₀ (fun n prev ↦ (hstep n prev).choose)
  have hseq_le : ∀ {a b : ℕ} (hab : a ≤ b) r,
      (V.map (homOfLE (hs_anti hab))).hom (seq b r).1 = (seq a r).1 := by
    intro a b hab r; induction hab with
    | refl =>
      have hid : homOfLE (hs_anti (le_refl a)) = 𝟙 (s a) := rfl
      rw [hid, V.map_id, ModuleCat.hom_id, LinearMap.id_apply]
    | @step b hab ih =>
      rw [map_homOfLE_comp V (hs_anti (Nat.le_succ b)) (hs_anti hab), LinearMap.comp_apply,
        (hstep b (seq b)).choose_spec r, ih]
  -- Step 3: Push forward from the earliest `s n ≤ t` (for `t ≤ t₀`) or from `t₀` (for `t₀ < t`).
  let idx : ∀ (t : R), t ∈ J → t ≤ t₀ → ℕ := fun t ht ht₀' ↦
    @Nat.find (fun n ↦ s n ≤ t) (Classical.decPred _) (hcoinit t ⟨ht, ht₀'⟩)
  have hidx_spec : ∀ (t : R) (ht : t ∈ J) (ht₀' : t ≤ t₀), s (idx t ht ht₀') ≤ t :=
    fun t ht ht₀' ↦ @Nat.find_spec (fun n ↦ s n ≤ t) (Classical.decPred _) (hcoinit t ⟨ht, ht₀'⟩)
  let v : ∀ (t : R), Fin m → V.obj t := fun t r ↦
    if ht : t ∈ J then
      if ht₀' : t ≤ t₀ then
        (V.map (homOfLE (hidx_spec t ht ht₀'))).hom (seq (idx t ht ht₀') r).1
      else (V.map (homOfLE (le_of_not_ge ht₀'))).hom (v₀ r).1
    else 0
  have hv_mem : ∀ (t : R), t ∈ J → ∀ r, v t r ∈ cutNum V C D t := by
    intro t ht r; dsimp [v]; rw [dite_eq_left ht]; split_ifs with ht₀'
    · rw [← map_cutNum_eq V (hsS _).1 ht _]; exact Submodule.mem_map_of_mem (seq _ r).2
    · rw [← map_cutNum_eq V ht₀ ht _]; exact Submodule.mem_map_of_mem (v₀ r).2
  have hv_notMem : ∀ (t : R), t ∉ J → ∀ r, v t r = 0 := fun t ht r ↦ by
    dsimp [v]; rw [dite_eq_right ht]
  have hv_t₀ : ∀ r, v t₀ r = (v₀ r).1 := fun r ↦ by
    dsimp [v]; rw [dite_eq_left ht₀, dite_eq_left (le_refl t₀)]
    exact hseq_le (Nat.zero_le (idx t₀ ht₀ le_rfl)) r
  have hv_map : ∀ ⦃t₁ t₂ : R⦄ (ht₁₂ : t₁ ≤ t₂), t₁ ∈ J → ∀ r,
      (V.map (homOfLE ht₁₂)).hom (v t₁ r) = v t₂ r := by
    intro t₁ t₂ ht₁₂ ht₁ r; by_cases ht₂ : t₂ ∈ J
    · by_cases ht₂₀ : t₂ ≤ t₀
      · have ht₁₀ : t₁ ≤ t₀ := ht₁₂.trans ht₂₀
        dsimp [v]; rw [dite_eq_left ht₁, dite_eq_left ht₂, dite_eq_left ht₁₀, dite_eq_left ht₂₀]
        have hn : idx t₂ ht₂ ht₂₀ ≤ idx t₁ ht₁ ht₁₀ :=
          @Nat.find_min' (fun n ↦ s n ≤ t₂) (Classical.decPred _) (hcoinit t₂ ⟨ht₂, ht₂₀⟩) _
            ((hidx_spec t₁ ht₁ ht₁₀).trans ht₁₂)
        rw [← LinearMap.comp_apply, ← map_homOfLE_comp V _ ht₁₂,
          map_homOfLE_comp V (hs_anti hn) (hidx_spec t₂ ht₂ ht₂₀),
          LinearMap.comp_apply, hseq_le hn r]
      · by_cases ht₁₀ : t₁ ≤ t₀
        · dsimp [v]
          rw [dite_eq_left ht₁, dite_eq_left ht₂, dite_eq_left ht₁₀, dite_eq_right ht₂₀]
          rw [← LinearMap.comp_apply, ← map_homOfLE_comp V _ ht₁₂,
            map_homOfLE_comp V (hs_anti (Nat.zero_le (idx t₁ ht₁ ht₁₀))) (le_of_not_ge ht₂₀),
            LinearMap.comp_apply]
          exact congrArg (V.map (homOfLE (le_of_not_ge ht₂₀))).hom
            (hseq_le (Nat.zero_le (idx t₁ ht₁ ht₁₀)) r)
        · dsimp [v]; rw [dite_eq_left ht₁, dite_eq_left ht₂, dite_eq_right ht₁₀,
            dite_eq_right ht₂₀, ← LinearMap.comp_apply, ← map_homOfLE_comp V _ ht₁₂]
    · rw [hv_notMem t₂ ht₂ r]
      exact map_eq_zero_of_mem_cutNum_notMem V ht₁₂ ht₁ ht₂ (hv_mem t₁ ht₁ r)
  exact ⟨v, hv_mem, hv_notMem, hv_t₀, hv_map⟩

private lemma exists_compatible_cut_vectors_totalOrder {R : Type u} [LinearOrder R] {k : Type u}
    [Field k] (V : Diagram R (ModuleCat.{u} k)) [IsPointwiseFiniteDimensional V]
    (C D : LowerSet R) (hCD : C < D) :
    ∃ v : ∀ (t : R), Fin (cutMultiplicity V C D) → V.obj t,
      (∀ (t : R) (_ : t ∈ (Cᶜ : Set R) ∩ D) (r : Fin (cutMultiplicity V C D)),
        v t r ∈ cutNum V C D t) ∧
      (∀ (t : R), t ∉ (Cᶜ : Set R) ∩ D → ∀ r, v t r = 0) ∧
      (∀ ⦃s t : R⦄ (hst : s ≤ t), s ∈ (Cᶜ : Set R) ∩ D → ∀ r,
        (V.map (homOfLE hst)).hom (v s r) = v t r) ∧
      (∀ (t : R) (_ : t ∈ (Cᶜ : Set R) ∩ D) (hmem : ∀ r, v t r ∈ cutNum V C D t),
        Submodule.span k (Set.range fun r ↦ (Submodule.Quotient.mk
          (⟨v t r, hmem r⟩ : cutNum V C D t) : cutSubquotient V C D t)) = ⊤) := by
  classical
  let m := cutMultiplicity V C D; let J : Set R := (Cᶜ : Set R) ∩ D
  obtain ⟨t₀, ht₀⟩ := exists_mem_compl_inter_of_lt hCD
  let b₀ : Module.Basis (Fin m) k (cutSubquotient V C D t₀) :=
    Module.finBasisOfFinrankEq k (cutSubquotient V C D t₀)
      (cutMultiplicity_eq_finrank V hCD ht₀).symm
  choose v₀ hv₀_mk using fun r : Fin m ↦ Submodule.Quotient.mk_surjective _ (b₀ r)
  have hcore : ∃ v : ∀ (t : R), Fin m → V.obj t,
      (∀ (t : R), t ∈ J → ∀ r, v t r ∈ cutNum V C D t) ∧
      (∀ (t : R), t ∉ J → ∀ r, v t r = 0) ∧
      (∀ r, v t₀ r = (v₀ r).1) ∧
      (∀ ⦃s t : R⦄ (hst : s ≤ t), s ∈ J → ∀ r, (V.map (homOfLE hst)).hom (v s r) = v t r) := by
    by_cases hbdd : ∃ M : ℕ, ∀ t ∈ {t : R | t ∈ J ∧ t ≤ t₀},
        Module.finrank k (cutNum V C D t) ≤ M
    · exact exists_coherent_cut_vectors_of_bddAbove V C D t₀ ht₀ v₀ hbdd
    · push Not at hbdd
      exact exists_coherent_cut_vectors_of_unbounded V C D t₀ ht₀ v₀ hbdd
  obtain ⟨v, hv_mem, hv_notMem, hv_t₀, hv_map⟩ := hcore
  refine ⟨v, hv_mem, hv_notMem, hv_map, fun t ht hmem ↦ ?_⟩
  have hspan₀ : Submodule.span k (Set.range fun r ↦
      (Submodule.Quotient.mk (v₀ r) : cutSubquotient V C D t₀)) = ⊤ := by
    rw [show (fun r ↦ (Submodule.Quotient.mk (v₀ r) : cutSubquotient V C D t₀)) = b₀ from
      funext hv₀_mk]; exact b₀.span_eq
  have hspan_map : ∀ {A B : Type _} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
      (e : A ≃ₗ[k] B) (f : Fin m → A) (g : Fin m → B), (∀ r, e (f r) = g r) →
      Submodule.span k (Set.range f) = ⊤ → Submodule.span k (Set.range g) = ⊤ := by
    intro _ _ _ _ _ _ e f g hfg hsp
    have himg := congrArg (Submodule.map e.toLinearMap) hsp
    rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range, ← Set.range_comp] at himg
    simpa only [Function.comp_def, LinearEquiv.coe_coe, hfg] using himg
  rcases le_total t₀ t with hle | hle
  · refine hspan_map (cutSubquotientEquiv V ht₀ ht hle) _ _ (fun r ↦ ?_) hspan₀
    rw [cutSubquotientEquiv_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext
      ((congrArg (V.map (homOfLE hle)).hom (hv_t₀ r).symm).trans (hv_map hle ht₀ r)))
  · refine hspan_map (cutSubquotientEquiv V ht ht₀ hle).symm _ _ (fun r ↦ ?_) hspan₀
    refine (cutSubquotientEquiv V ht ht₀ hle).injective ?_
    rw [LinearEquiv.apply_symm_apply, cutSubquotientEquiv_mk]
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext ((hv_t₀ r).symm.trans (hv_map hle ht r).symm))

private noncomputable def directSumIntervalObjEquiv {P : Type*} [Preorder P] {k : Type u}
    [Ring k] {ι : Type*} (I : ι → Set P) [∀ e, (I e).OrdConnected] (t : P)
    [Fintype {e : ι // t ∈ I e}] :
    (⨁ e : ι, ((intervalModule k (I e)).obj t : Type u)) ≃ₗ[k] ({e : ι // t ∈ I e} →₀ k) := by
  classical
  let St := {e : ι // t ∈ I e}; let F := fun e ↦ intervalModule k (I e)
  refine
    { toFun := fun x ↦ Finsupp.onFinset Finset.univ
        (fun z ↦ intervalModuleObjLinearEquiv k z.2 (x z.1)) (fun _ _ ↦ Finset.mem_univ _)
      map_add' := fun x y ↦ by ext z; simp only [Finsupp.coe_add, Pi.add_apply,
        Finsupp.onFinset_apply, DirectSum.add_apply, map_add]
      map_smul' := fun c x ↦ by ext z; simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, Finsupp.onFinset_apply, DirectSum.smul_apply, map_smul]
      invFun := fun f ↦ ∑ z : St, f z • DirectSum.lof k ι (fun e ↦ ((F e).obj t : Type u))
        z.1 ((intervalModuleObjLinearEquiv k z.2).symm 1)
      left_inv := fun x ↦ DirectSum.ext_component k fun e ↦ ?_
      right_inv := fun f ↦ ?_ }
  · rw [map_sum]; by_cases hte : t ∈ I e
    · let z : St := ⟨e, hte⟩; rw [Finset.sum_eq_single z]
      · dsimp only [z]; rw [map_smul, DirectSum.component.lof_self, Finsupp.onFinset_apply,
          ← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
        exact (DirectSum.apply_eq_component k x e).symm
      · intro z' _ hz'; have hne : z'.1 ≠ e := fun h ↦ hz' (Subtype.ext h)
        rw [map_smul, DirectSum.component.of, dite_eq_right hne, smul_zero]
      · intro hz'; exact (hz' (Finset.mem_univ z)).elim
    · have : Subsingleton ((F e).obj t) := subsingleton_intervalModule_obj_of_notMem k hte
      exact Subsingleton.elim _ _
  · ext z; simp only [Finsupp.onFinset_apply]
    rw [DirectSum.apply_eq_component k, map_sum, Finset.sum_eq_single z]
    · rw [map_smul, DirectSum.component.lof_self, map_smul, LinearEquiv.apply_symm_apply,
        smul_eq_mul, mul_one]
    · intro z' _ hz'; have hne : z'.1 ≠ z.1 := fun h ↦ hz' (Subtype.ext h)
      rw [map_smul, DirectSum.component.of, dite_eq_right hne, smul_zero]
    · intro hz'; exact (hz' (Finset.mem_univ z)).elim

private lemma directSumIntervalObjEquiv_symm_single {P : Type*} [Preorder P] {k : Type u}
    [Ring k] {ι : Type*} [DecidableEq ι] (I : ι → Set P) [∀ e, (I e).OrdConnected] (t : P)
    [Fintype {e : ι // t ∈ I e}] (z : {e : ι // t ∈ I e}) :
    (directSumIntervalObjEquiv I t).symm (Finsupp.single z (1 : k)) =
      DirectSum.lof k ι (fun e ↦ ((intervalModule k (I e)).obj t : Type u)) z.1
        ((intervalModuleObjLinearEquiv k z.2).symm 1) := by
  rw [LinearEquiv.symm_apply_eq]; ext z'; dsimp [directSumIntervalObjEquiv]
  by_cases h : z' = z
  · subst h; rw [Finsupp.single_eq_same, DirectSum.lof_apply, LinearEquiv.apply_symm_apply]
  · have hne : z.1 ≠ z'.1 := fun heq ↦ h (Subtype.ext heq.symm)
    rw [Finsupp.single_eq_of_ne h, DirectSum.apply_eq_component k, DirectSum.component.of,
      dite_eq_right hne, map_zero]

/-- **Botnan–Crawley-Boevey Theorem**: every pointwise finite-dimensional persistence module over
an arbitrary linearly ordered set `R` decomposes as an indexed direct sum of interval persistence
modules. -/
theorem exists_iso_directSum_intervalModule {R : Type u} [LinearOrder R] {k : Type u} [Field k]
    (V : Diagram R (ModuleCat.{u} k)) [IsPointwiseFiniteDimensional V] :
    ∃ (ι : Type u) (I : ι → Set R) (hI : ∀ e, (I e).Nonempty ∧ (I e).OrdConnected),
      Nonempty (V ≅ directSumDiagram fun e ↦ let _ := (hI e).2; intervalModule k (I e)) := by
  classical
  let CutPair : Type u := {p : LowerSet R × LowerSet R // p.1 < p.2}
  let ι : Type u := Σ p : CutPair, Fin (cutMultiplicity V p.1.1 p.1.2)
  let I : ι → Set R := fun e ↦ (e.1.1.1ᶜ : Set R) ∩ e.1.1.2
  have hI : ∀ e, (I e).Nonempty ∧ (I e).OrdConnected := fun e ↦
    ⟨exists_mem_compl_inter_of_lt e.1.2,
     e.1.1.1.lower.compl.ordConnected.inter e.1.1.2.lower.ordConnected⟩
  let F : ι → Diagram R (ModuleCat.{u} k) := fun e ↦ let _ := (hI e).2; intervalModule k (I e)
  -- Step 1: Assemble compatible cut vectors into interval morphisms `η` and `Φ : ⨁ F ⟶ V`.
  choose vec hvec_mem hvec_notMem hvec_map hvec_span using fun p : CutPair ↦
    exists_compatible_cut_vectors_totalOrder V p.1.1 p.1.2 p.2
  let η : ∀ e : ι, F e ⟶ V := fun e ↦
    { app := fun t ↦ ModuleCat.ofHom
        { toFun := fun (g : (F e).obj t) ↦ if ht : t ∈ I e then
              (@intervalModuleObjLinearEquiv R _ k _ (I e) (hI e).2 t ht g) • vec e.1 t e.2
            else 0
          map_add' := fun (g₁ g₂ : (F e).obj t) ↦ by
            split_ifs with ht
            · change (@intervalModuleObjLinearEquiv R _ k _ (I e) (hI e).2 t ht (g₁ + g₂)) • _ = _
              rw [map_add, add_smul]
            · simp
          map_smul' := fun c (g : (F e).obj t) ↦ by
            split_ifs with ht
            · change (@intervalModuleObjLinearEquiv R _ k _ (I e) (hI e).2 t ht (c • g)) • _ = _
              rw [map_smul, smul_eq_mul, mul_smul]; rfl
            · simp }
      naturality := fun {s t} f ↦ by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro (g : (F e).obj s)
        have hst : s ≤ t := leOfHom f; obtain rfl : f = homOfLE hst := Subsingleton.elim _ _
        let _ := (hI e).2
        change (if ht : t ∈ I e then (@intervalModuleObjLinearEquiv R _ k _ (I e) (hI e).2 t ht
            ((F e).map (homOfLE hst) g)) • vec e.1 t e.2 else 0) =
          (V.map (homOfLE hst)).hom (if hs : s ∈ I e then
            (@intervalModuleObjLinearEquiv R _ k _ (I e) (hI e).2 s hs g) • vec e.1 s e.2 else 0)
        by_cases hs : s ∈ I e
        · by_cases ht : t ∈ I e
          · rw [dite_eq_left hs, dite_eq_left ht, map_smul, hvec_map e.1 hst hs e.2]
            exact congrArg (· • vec e.1 t e.2)
              (intervalModuleObjLinearEquiv_map_apply k (homOfLE hst) hs ht g)
          · rw [dite_eq_left hs, dite_eq_right ht, map_smul, hvec_map e.1 hst hs e.2,
              hvec_notMem e.1 t ht e.2, smul_zero]
        · have hzero : ((F e).map (homOfLE hst)).hom g = 0 := by
            rw [@intervalModule_map_eq_zero_of_notMem_left R _ k _ (I e) (hI e).2 s t
              (homOfLE hst) hs]; rfl
          rw [dite_eq_right hs]
          change (if ht : t ∈ I e then (@intervalModuleObjLinearEquiv R _ k _ (I e) (hI e).2 t ht
            (((F e).map (homOfLE hst)).hom g)) • vec e.1 t e.2 else 0) = _
          rw [hzero, map_zero]; split_ifs with ht
          · rw [map_zero, zero_smul]
          · rfl }
  let Φ : directSumDiagram F ⟶ V := directSumDiagram.desc F η
  -- Step 2: At each `t : R`, extract finite image/kernel flags and a Zassenhaus basis `bV`.
  have hIso : ∀ t : R, IsIso (Φ.app t) := by
    intro t
    obtain ⟨m, e_im, Fflag, hF0, hFm, hFstep⟩ :=
      exists_flag_of_cutPairs (Set.Iic (LowerSet.Iio t)) (fun C ↦ imBelowMinus V C t)
        (fun C ↦ imBelowPlus V C t) (fun _ _ hC ↦ imBelowPlus_le_imBelowMinus_of_lt V hC t)
        (fun C ↦ imBelowMinus_le_imBelowPlus V C t) (fun w hw ↦ exists_cut_im_of_ne_zero V t hw)
    obtain ⟨n, e_ker, Gflag, hG0, hGn, hGstep⟩ :=
      exists_flag_of_cutPairs (Set.Ici (LowerSet.Iic t)) (fun D ↦ kerAboveMinus V D t)
        (fun D ↦ kerAbovePlus V D t) (fun _ _ hD ↦ kerAbovePlus_le_kerAboveMinus_of_lt V hD t)
        (fun D ↦ kerAboveMinus_le_kerAbovePlus V D t) (fun w hw ↦ exists_cut_ker_of_ne_zero V t hw)
    have hlt_cut : ∀ (i : Fin m) (j : Fin n), (e_im i).1 < (e_ker j).1 := fun i j ↦
      lt_of_le_of_lt (e_im i).2.1 (lt_of_lt_of_le (LowerSet.coe_ssubset_coe.mp ⟨fun _ ↦ le_of_lt,
        fun h ↦ lt_irrefl t (h (show t ∈ (LowerSet.Iic t : Set R) from le_refl t))⟩)
        (e_ker j).2.1)
    let p_ij : Fin m → Fin n → CutPair := fun i j ↦ ⟨((e_im i).1, (e_ker j).1), hlt_cut i j⟩
    have ht_ij : ∀ i j, t ∈ ((p_ij i j).1.1ᶜ : Set R) ∩ (p_ij i j).1.2 := fun i j ↦
      ⟨fun htC ↦ lt_irrefl t ((e_im i).2.1 htC), (e_ker j).2.1 le_rfl⟩
    let qEquiv (i : Fin m) (j : Fin n) :
        twoFlagQuo Fflag Gflag i j ≃ₗ[k] cutSubquotient V (e_im i).1 (e_ker j).1 t :=
      subquotientOfEq (by rw [(hFstep i).2, (hGstep j).2]; rfl)
        (by rw [(hFstep i).1, (hFstep i).2, (hGstep j).1, (hGstep j).2]; rfl)
    have hfin_ij : ∀ i j, Module.finrank k (twoFlagQuo Fflag Gflag i j) =
        cutMultiplicity V (p_ij i j).1.1 (p_ij i j).1.2 := fun i j ↦
      (qEquiv i j).finrank_eq.trans (cutMultiplicity_eq_finrank V (p_ij i j).2 (ht_ij i j)).symm
    let v_flag : ∀ (i : Fin m) (j : Fin n),
        Fin (Module.finrank k (twoFlagQuo Fflag Gflag i j)) → ↥(Fflag i.succ ⊓ Gflag j.succ) :=
      fun i j r ↦ ⟨vec (p_ij i j) t (Fin.cast (hfin_ij i j) r), by
        have hm := hvec_mem (p_ij i j) t (ht_ij i j) (Fin.cast (hfin_ij i j) r)
        change _ ∈ imBelowPlus V (e_im i).1 t ⊓ kerAbovePlus V (e_ker j).1 t at hm
        rwa [← (hFstep i).2, ← (hGstep j).2] at hm⟩
    have hspan_flag : ∀ (i : Fin m) (j : Fin n), Submodule.span k (Set.range fun r ↦
        (Submodule.Quotient.mk (v_flag i j r) : twoFlagQuo Fflag Gflag i j)) = ⊤ := fun i j ↦ by
      have heq_sp := congrArg (Submodule.map (qEquiv i j).symm.toLinearMap)
        (hvec_span (p_ij i j) t (ht_ij i j) (hvec_mem (p_ij i j) t (ht_ij i j)))
      rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range, ← Set.range_comp] at heq_sp
      have hq_mk : ∀ r, (qEquiv i j) (Submodule.Quotient.mk (v_flag i j r)) =
          Submodule.Quotient.mk (⟨vec (p_ij i j) t (Fin.cast (hfin_ij i j) r),
            hvec_mem (p_ij i j) t (ht_ij i j) _⟩ : cutNum V (e_im i).1 (e_ker j).1 t) :=
        fun r ↦ subquotientOfEq_mk _ _ _
      have hrng : (Set.range fun r ↦ (Submodule.Quotient.mk (v_flag i j r) :
            twoFlagQuo Fflag Gflag i j)) = Set.range ((qEquiv i j).symm.toLinearMap ∘ fun r ↦
              Submodule.Quotient.mk (⟨vec (p_ij i j) t r,
                hvec_mem (p_ij i j) t (ht_ij i j) r⟩ : cutNum V (e_im i).1 (e_ker j).1 t)) := by
        ext q; simp only [Set.mem_range, Function.comp_apply, LinearEquiv.coe_toLinearMap]
        refine ⟨fun ⟨r, h⟩ ↦ ⟨Fin.cast (hfin_ij i j) r, h ▸ (qEquiv i j).injective
          (by rw [LinearEquiv.apply_symm_apply, hq_mk])⟩, fun ⟨r, h⟩ ↦
          ⟨Fin.cast (hfin_ij i j).symm r, h ▸ (qEquiv i j).injective
            (by rw [LinearEquiv.apply_symm_apply, hq_mk]; simp)⟩⟩
      rw [hrng]; exact heq_sp
    let bV := basisOfTwoFlags Fflag Gflag hF0 hFm hG0 hGn v_flag hspan_flag
    -- Step 3: Bijectively identify active intervals at `t` with `Idx` and show `Φ.app t` is iso.
    let Idx := Σ p : Fin m × Fin n, Fin (Module.finrank k (twoFlagQuo Fflag Gflag p.1 p.2))
    let St := {e : ι // t ∈ I e}
    have hzero_outside : ∀ (p : CutPair), t ∈ (p.1.1ᶜ : Set R) ∩ p.1.2 →
        p.1.1 ∉ Set.range (fun i : Fin m ↦ (e_im i).1) ∨
        p.1.2 ∉ Set.range (fun j : Fin n ↦ (e_ker j).1) → cutMultiplicity V p.1.1 p.1.2 = 0 := by
      intro p htp hnot; rw [cutMultiplicity_eq_finrank V p.2 htp]
      have hsub : Subsingleton (cutSubquotient V p.1.1 p.1.2 t) := by
        rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]; rintro ⟨x, hx⟩ _
        rw [Submodule.mem_comap, Submodule.coe_subtype, cutDen_def]
        rcases hnot with him_not | hker_not
        · have him_eq : imBelowMinus V p.1.1 t = imBelowPlus V p.1.1 t := by
            by_contra hne; exact him_not ⟨e_im.symm ⟨p.1.1, fun _ hr ↦ lt_of_not_ge fun hle ↦
              htp.1 (p.1.1.lower hle hr), lt_of_le_of_ne (imBelowMinus_le_imBelowPlus V p.1.1 t)
              hne⟩, congrArg Subtype.val (e_im.apply_symm_apply _)⟩
          exact Submodule.mem_sup_left ⟨him_eq.symm ▸ hx.1, hx.2⟩
        · have hker_eq : kerAboveMinus V p.1.2 t = kerAbovePlus V p.1.2 t := by
            by_contra hne; exact hker_not ⟨e_ker.symm ⟨p.1.2, fun _ hr ↦ p.1.2.lower hr htp.2,
              lt_of_le_of_ne (kerAboveMinus_le_kerAbovePlus V p.1.2 t) hne⟩,
              congrArg Subtype.val (e_ker.apply_symm_apply _)⟩
          exact Submodule.mem_sup_right ⟨hx.1, hker_eq.symm ▸ hx.2⟩
      exact Module.finrank_zero_of_subsingleton
    let toSt : Idx → St := fun ⟨⟨i, j⟩, r⟩ ↦ ⟨⟨p_ij i j, Fin.cast (hfin_ij i j) r⟩, ht_ij i j⟩
    have htoSt_bij : Function.Bijective toSt := ⟨by
      rintro ⟨⟨i₁, j₁⟩, r₁⟩ ⟨⟨i₂, j₂⟩, r₂⟩ h
      have hi : i₁ = i₂ := e_im.injective (Subtype.ext (congrArg (fun z : St ↦ z.1.1.1.1) h))
      have hj : j₁ = j₂ := e_ker.injective (Subtype.ext (congrArg (fun z : St ↦ z.1.1.1.2) h))
      subst hi hj; exact congrArg (Sigma.mk (i₁, j₁)) (Fin.ext (by
        have := congrArg (fun z : St ↦ (z.1.2 : ℕ)) h; simpa [toSt] using this)), by
      rintro ⟨⟨p, r⟩, htp⟩
      have hpos : cutMultiplicity V p.1.1 p.1.2 ≠ 0 := fun h0 ↦ by have := r.2; omega
      obtain ⟨i, hi⟩ := by_contra fun hnot ↦ hpos (hzero_outside p htp (Or.inl hnot))
      obtain ⟨j, hj⟩ := by_contra fun hnot ↦ hpos (hzero_outside p htp (Or.inr hnot))
      have hp_eq : p = p_ij i j := Subtype.ext (Prod.ext hi.symm hj.symm)
      subst hp_eq; exact ⟨⟨(i, j), Fin.cast (hfin_ij i j).symm r⟩, by simp [toSt]⟩⟩
    let eIdx : Idx ≃ St := Equiv.ofBijective toSt htoSt_bij
    have : Fintype St := Fintype.ofEquiv Idx eIdx; let _ := fun e ↦ (hI e).2
    let sumEquiv : (directSumDiagram F).obj t ≃ₗ[k] (Idx →₀ k) :=
      (directSumIntervalObjEquiv I t).trans (Finsupp.domLCongr eIdx.symm)
    have hsingle : ∀ z : Idx, (Φ.app t).hom (sumEquiv.symm (Finsupp.single z (1 : k))) = bV z := by
      intro z
      have hsum : sumEquiv.symm (Finsupp.single z (1 : k)) =
          DirectSum.lof k ι (fun e ↦ ((F e).obj t : Type u)) (eIdx z).1
            ((@intervalModuleObjLinearEquiv R _ k _ (I (eIdx z).1)
              (hI _).2 t (eIdx z).2).symm 1) := by
        change (directSumIntervalObjEquiv I t).symm
            ((Finsupp.domLCongr (R := k) (M := k) eIdx.symm).symm (Finsupp.single z (1 : k))) = _
        have hdom : (Finsupp.domLCongr (R := k) (M := k) eIdx.symm).symm
            (Finsupp.single z (1 : k)) = Finsupp.single (eIdx z) (1 : k) := by
          change Finsupp.equivMapDomain eIdx (Finsupp.single z (1 : k)) = _
          exact Finsupp.equivMapDomain_single eIdx z (1 : k)
        rw [hdom]; exact (directSumIntervalObjEquiv_symm_single I t (eIdx z)).trans (by congr!)
      rw [hsum]
      have hdesc : (Φ.app t).hom (DirectSum.lof k ι (fun e ↦ ((F e).obj t : Type u)) (eIdx z).1
            ((@intervalModuleObjLinearEquiv R _ k _ (I (eIdx z).1)
              (hI _).2 t (eIdx z).2).symm 1)) =
          ((η (eIdx z).1).app t).hom ((@intervalModuleObjLinearEquiv R _ k _ (I (eIdx z).1)
            (hI _).2 t (eIdx z).2).symm 1) := by
        change ((directSumDiagram.desc F η).app t).hom _ = _
        rw [directSumDiagram.desc_app_hom F η t]
        exact DirectSum.toModule_lof (R := k) (M := fun e ↦ ((F e).obj t : Type u))
          (φ := fun e ↦ ((η e).app t).hom) (eIdx z).1 _
      have hη : ((η (eIdx z).1).app t).hom
          ((@intervalModuleObjLinearEquiv R _ k _ (I (eIdx z).1) (hI _).2 t (eIdx z).2).symm 1) =
          vec (eIdx z).1.1 t (eIdx z).1.2 := by
        dsimp [η]; change (if ht : t ∈ I (eIdx z).1 then
          (@intervalModuleObjLinearEquiv R _ k _ (I (eIdx z).1) (hI _).2 t ht
            ((@intervalModuleObjLinearEquiv R _ k _ (I (eIdx z).1)
              (hI _).2 t (eIdx z).2).symm 1)) • vec (eIdx z).1.1 t (eIdx z).1.2 else 0) = _
        rw [dite_eq_left (eIdx z).2, LinearEquiv.apply_symm_apply, one_smul]
      rw [hdesc, hη]; rcases z with ⟨⟨i, j⟩, r⟩; simp [bV, basisOfTwoFlags, v_flag, eIdx, toSt]
    have heq_hom : (Φ.app t).hom =
        (Finsupp.basisSingleOne.equiv bV (Equiv.refl Idx)).toLinearMap.comp
          sumEquiv.toLinearMap := by
      refine LinearMap.ext fun x ↦ ?_; obtain ⟨f, rfl⟩ := sumEquiv.symm.surjective x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      refine Finsupp.induction f (by simp) fun z c f _ _ ih ↦ ?_
      have hsc : Finsupp.single z c = c • Finsupp.single z (1 : k) := by simp
      have hbe : (Finsupp.basisSingleOne.equiv bV (Equiv.refl Idx)) (Finsupp.single z (1 : k)) =
          bV z := by
        rw [show Finsupp.single z (1 : k) = Finsupp.basisSingleOne z from rfl,
          Module.Basis.equiv_apply, Equiv.refl_apply]
      rw [hsc, map_add, map_smul, map_add, map_smul, map_add, map_smul, ih, hsingle z, hbe]
    let eObj : (directSumDiagram F).obj t ≃ₗ[k] V.obj t := LinearEquiv.ofBijective (Φ.app t).hom
      (by rw [heq_hom]
          exact (Finsupp.basisSingleOne.equiv bV (Equiv.refl Idx)).bijective.comp
            sumEquiv.bijective)
    change IsIso eObj.toModuleIso.hom; infer_instance
  have : IsIso Φ := NatIso.isIso_of_isIso_app Φ; exact ⟨ι, I, hI, ⟨(asIso Φ).symm⟩⟩

end BotnanCrawleyBoevey

/-! ### Multiplicity identities for `ℕ`-indexed persistence modules -/

section NatMultiplicity

private lemma intervalLowerCut_Ico_nat {b d : ℕ} (hbd : b < d) :
    intervalLowerCut (Set.Ico b d) = LowerSet.Iio b := by
  ext x; simp only [SetLike.mem_coe, mem_intervalLowerCut_iff, LowerSet.mem_Iio_iff]
  exact ⟨fun hx ↦ hx b ⟨le_rfl, hbd⟩, fun hx y hy ↦ lt_of_lt_of_le hx hy.1⟩

private lemma intervalUpperCut_Ico_nat {b d : ℕ} (hbd : b < d) :
    intervalUpperCut (Set.Ico b d) = LowerSet.Iio d := by
  ext x; simp only [SetLike.mem_coe, mem_intervalUpperCut_iff, LowerSet.mem_Iio_iff]
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ lt_of_le_of_lt hxy hy.2, fun hx ↦ ?_⟩
  exact ⟨d - 1, ⟨by omega, by omega⟩, by omega⟩

private lemma kerAbovePlus_Iio_nat {k : Type u} [Field k] (V : Diagram ℕ (ModuleCat.{u} k))
    {t d : ℕ} (htd : t ≤ d) :
    kerAbovePlus V (LowerSet.Iio d) t = LinearMap.ker (V.map (homOfLE htd)).hom := by
  rw [kerAbovePlus_def]
  refine le_antisymm
    (iInf₂_le (f := fun u (hu : u ∉ LowerSet.Iio d ∧ t ≤ u) ↦
      LinearMap.ker (V.map (homOfLE hu.2)).hom) d ⟨by simp, htd⟩)
    (le_iInf₂ fun u hu ↦ ?_)
  have hdu : d ≤ u := Nat.le_of_not_lt (by simpa using hu.1)
  exact ker_map_mono V htd hdu

private lemma kerAboveMinus_Iio_nat {k : Type u} [Field k] (V : Diagram ℕ (ModuleCat.{u} k))
    {t d : ℕ} (htd : t < d) :
    kerAboveMinus V (LowerSet.Iio d) t =
      LinearMap.ker (V.map (homOfLE (show t ≤ d - 1 by omega))).hom := by
  rw [kerAboveMinus_def]
  refine le_antisymm (iSup₂_le fun u hu ↦ ?_)
    (le_iSup₂ (f := fun u (hu : u ∈ LowerSet.Iio d ∧ t ≤ u) ↦
      LinearMap.ker (V.map (homOfLE hu.2)).hom) (d - 1) ⟨by simp; omega, by omega⟩)
  have hu_lt : u < d := by simpa using hu.1
  exact ker_map_mono V hu.2 (by omega : u ≤ d - 1)

/-- If the transition map `V(0 ≤ d)` is injective on a pointwise finite-dimensional `ℕ`-indexed
persistence module `V` (`0 < d`), then `[0, d)` has multiplicity `0` in `V`. -/
theorem intervalMultiplicity_Ico_eq_zero_of_injective_zero {k : Type u} [Field k]
    (V : Diagram ℕ (ModuleCat.{u} k)) [IsPointwiseFiniteDimensional V] {d : ℕ} (hd : 0 < d)
    (hinj : Function.Injective (V.map (homOfLE (Nat.zero_le d))).hom) :
    intervalMultiplicity V (Set.Ico 0 d) = 0 := by
  rw [intervalMultiplicity_eq_finrank V (J := Set.Ico 0 d) ⟨0, le_rfl, hd⟩
    Set.ordConnected_Ico ⟨le_rfl, hd⟩]
  have hker : kerAbovePlus V (intervalUpperCut (Set.Ico 0 d)) 0 = ⊥ := by
    rw [intervalUpperCut_Ico_nat hd, kerAbovePlus_Iio_nat V (Nat.zero_le d)]
    exact LinearMap.ker_eq_bot.mpr hinj
  have hnum : cutNum V (intervalLowerCut (Set.Ico 0 d)) (intervalUpperCut (Set.Ico 0 d)) 0 = ⊥ := by
    rw [cutNum_def, hker, inf_bot_eq]
  have : Subsingleton
      (cutSubquotient V (intervalLowerCut (Set.Ico 0 d)) (intervalUpperCut (Set.Ico 0 d)) 0) := by
    rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]; rintro ⟨x, hx⟩ _
    rw [hnum, Submodule.mem_bot] at hx
    subst hx; exact zero_mem _
  exact Module.finrank_zero_of_subsingleton

/-- If the transition map `V(0 ≤ d)` is an isomorphism on a pointwise finite-dimensional `ℕ`-indexed
persistence module `V` (`0 < d`), then `[0, d)` has multiplicity `0` in `V`. -/
theorem intervalMultiplicity_Ico_eq_zero_of_isIso_zero {k : Type u} [Field k]
    (V : Diagram ℕ (ModuleCat.{u} k)) [IsPointwiseFiniteDimensional V] {d : ℕ} (hd : 0 < d)
    [IsIso (V.map (homOfLE (Nat.zero_le d)))] :
    intervalMultiplicity V (Set.Ico 0 d) = 0 :=
  intervalMultiplicity_Ico_eq_zero_of_injective_zero V hd
    (asIso (V.map (homOfLE (Nat.zero_le d)))).toLinearEquiv.injective

/-- If `0 < b < d` and the transition map `V(0 ≤ b)` is surjective on a pointwise finite-dimensional
`ℕ`-indexed persistence module `V`, then `[b, d)` has multiplicity `0` in `V`. -/
theorem intervalMultiplicity_Ico_eq_zero_of_surjective_zero {k : Type u} [Field k]
    (V : Diagram ℕ (ModuleCat.{u} k)) [IsPointwiseFiniteDimensional V] {b d : ℕ}
    (hb : 0 < b) (hbd : b < d)
    (hsurj : Function.Surjective (V.map (homOfLE (Nat.zero_le b))).hom) :
    intervalMultiplicity V (Set.Ico b d) = 0 := by
  rw [intervalMultiplicity_eq_finrank V (J := Set.Ico b d) ⟨b, le_rfl, hbd⟩
    Set.ordConnected_Ico ⟨le_rfl, hbd⟩]
  have himM : imBelowMinus V (intervalLowerCut (Set.Ico b d)) b = ⊤ := by
    rw [intervalLowerCut_Ico_nat hbd, eq_top_iff, ← LinearMap.range_eq_top.mpr hsurj,
      imBelowMinus_def]
    exact le_iSup₂ (f := fun s (hs : s ∈ LowerSet.Iio b ∧ s ≤ b) ↦
      LinearMap.range (V.map (homOfLE hs.2)).hom) 0 ⟨by simpa using hb, Nat.zero_le b⟩
  have : Subsingleton
      (cutSubquotient V (intervalLowerCut (Set.Ico b d)) (intervalUpperCut (Set.Ico b d)) b) := by
    rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]; rintro ⟨x, hx⟩ _
    rw [Submodule.mem_comap, Submodule.coe_subtype, cutDen_def]
    exact Submodule.mem_sup_left ⟨himM.symm ▸ trivial, hx.2⟩
  exact Module.finrank_zero_of_subsingleton

/-- If `b < d`, `N < d`, and `V.obj m` is subsingleton for all `m ≥ N`, then `[b, d)` has
multiplicity `0` in `V`. -/
theorem intervalMultiplicity_Ico_eq_zero_of_subsingleton {k : Type u} [Field k]
    (V : Diagram ℕ (ModuleCat.{u} k)) [IsPointwiseFiniteDimensional V] {b d N : ℕ}
    (hbd : b < d) (hNd : N < d) (hsub : ∀ m ≥ N, Subsingleton (V.obj m)) :
    intervalMultiplicity V (Set.Ico b d) = 0 := by
  have ht : d - 1 ∈ Set.Ico b d := ⟨by omega, by omega⟩
  rw [intervalMultiplicity_eq_finrank V (J := Set.Ico b d) ⟨b, le_rfl, hbd⟩
    Set.ordConnected_Ico ht]
  have : Subsingleton (V.obj (d - 1)) := hsub (d - 1) (by omega)
  have : Subsingleton (cutSubquotient V (intervalLowerCut (Set.Ico b d))
      (intervalUpperCut (Set.Ico b d)) (d - 1)) := by
    rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]; rintro ⟨x, hx⟩ _
    have hx0 : x = 0 := Subsingleton.elim x 0
    subst hx0; exact zero_mem _
  exact Module.finrank_zero_of_subsingleton

/-- For a pointwise finite-dimensional `ℕ`-indexed persistence module `V` that vanishes above `N`,
the dimension of `V.obj 0` equals the sum of multiplicities of `[0, d)` for `1 ≤ d ≤ N + 1`. -/
theorem finrank_obj_zero_eq_sum_intervalMultiplicity_Ico {k : Type u} [Field k]
    (V : Diagram ℕ (ModuleCat.{u} k)) [IsPointwiseFiniteDimensional V] {N : ℕ}
    (hsub : ∀ m > N, Subsingleton (V.obj m)) :
    Module.finrank k (V.obj 0) =
      ∑ d ∈ Finset.Icc 1 (N + 1), intervalMultiplicity V (Set.Ico 0 d) := by
  let K : ℕ → Submodule k (V.obj 0) := fun d ↦
    LinearMap.ker (V.map (homOfLE (Nat.zero_le d))).hom
  have hstep : ∀ d : ℕ, 0 < d →
      intervalMultiplicity V (Set.Ico 0 d) + Module.finrank k (K (d - 1)) =
        Module.finrank k (K d) := fun d hd ↦ by
    rw [intervalMultiplicity_eq_finrank V (J := Set.Ico 0 d) ⟨0, le_rfl, hd⟩
      Set.ordConnected_Ico ⟨le_rfl, hd⟩]
    have hC : intervalLowerCut (Set.Ico 0 d) = LowerSet.Iio 0 := intervalLowerCut_Ico_nat hd
    have hD : intervalUpperCut (Set.Ico 0 d) = LowerSet.Iio d := intervalUpperCut_Ico_nat hd
    have hC_bot : LowerSet.Iio (0 : ℕ) = ⊥ := by ext x; simp
    have hnum : cutNum V (intervalLowerCut (Set.Ico 0 d)) (intervalUpperCut (Set.Ico 0 d)) 0 =
        K d := by
      rw [cutNum_def, hC, hD, imBelowPlus_Iio, top_inf_eq, kerAbovePlus_Iio_nat V (Nat.zero_le d)]
    have hden : cutDen V (intervalLowerCut (Set.Ico 0 d)) (intervalUpperCut (Set.Ico 0 d)) 0 =
        K (d - 1) := by
      rw [cutDen_def, hC, hD, imBelowPlus_Iio, top_inf_eq, hC_bot, imBelowMinus_bot, bot_inf_eq,
        bot_sup_eq, kerAboveMinus_Iio_nat V hd]
    rw [(subquotientOfEq (k := k) hnum hden).finrank_eq]
    have hle : K (d - 1) ≤ K d := ker_map_mono V (Nat.zero_le (d - 1)) (Nat.sub_le d 1)
    have hcomap : Module.finrank k ((K (d - 1)).comap (K d).subtype) =
        Module.finrank k (K (d - 1)) := (Submodule.submoduleOfEquivOfLe hle).finrank_eq
    rw [← hcomap]; exact ((K (d - 1)).comap (K d).subtype).finrank_quotient_add_finrank
  have hsum : ∀ n : ℕ,
      (∑ d ∈ Finset.Icc 1 n, intervalMultiplicity V (Set.Ico 0 d)) + Module.finrank k (K 0) =
        Module.finrank k (K n) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), add_assoc, ih]
      simpa using hstep (n + 1) (Nat.succ_pos n)
  have hK0 : Module.finrank k (K 0) = 0 := by
    have : K 0 = ⊥ := ker_map_refl_eq_bot V 0
    rw [this]; exact finrank_bot k (V.obj 0)
  have hKN : Module.finrank k (K (N + 1)) = Module.finrank k (V.obj 0) := by
    have : Subsingleton (V.obj (N + 1)) := hsub (N + 1) (Nat.lt_succ_self N)
    have htop : K (N + 1) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      rw [LinearMap.mem_ker]; exact Subsingleton.elim _ 0
    rw [htop]; exact finrank_top k (V.obj 0)
  have hfinal := hsum (N + 1)
  rw [hK0, add_zero, hKN] at hfinal
  exact hfinal.symm

end NatMultiplicity

/-! ### Isomorphism invariance and uniqueness up to reordering over linear orders -/

section LinearOrderUniqueness

/-- Half-open interval multiplicities are invariant under natural isomorphism of persistence
modules. -/
theorem intervalMultiplicity_Ico_congr_iso {R : Type*} [LinearOrder R] {k : Type u} [Field k]
    {V W : Diagram R (ModuleCat.{u} k)} (e : V ≅ W) (b d : R) :
    intervalMultiplicity V (Set.Ico b d) = intervalMultiplicity W (Set.Ico b d) :=
  intervalMultiplicity_congr_iso e (Set.Ico b d)

/-- **Uniqueness up to reordering** in Botnan–Crawley-Boevey Theorem 1.2: if a pointwise
finite-dimensional persistence module `V` over a totally ordered set `R` admits two decompositions
into nonempty interval modules indexed by `ι₁` and `ι₂`, then there exists a bijection
`e : ι₁ ≃ ι₂` preserving intervals (`∀ i, J (e i) = I i`). -/
theorem equiv_of_iso_directSum_intervalModule {R : Type*} [LinearOrder R] {k : Type u} [Field k]
    (V : Diagram R (ModuleCat.{u} k)) [IsPointwiseFiniteDimensional V]
    {ι₁ ι₂ : Type u} (I : ι₁ → Set R) (J : ι₂ → Set R)
    (hI : ∀ i, (I i).Nonempty ∧ Set.OrdConnected (I i))
    (hJ : ∀ j, (J j).Nonempty ∧ Set.OrdConnected (J j))
    (e₁ : V ≅ directSumDiagram (fun i ↦ have := (hI i).2; intervalModule k (I i)))
    (e₂ : V ≅ directSumDiagram (fun j ↦ have := (hJ j).2; intervalModule k (J j))) :
    ∃ e : ι₁ ≃ ι₂, ∀ i, J (e i) = I i := by
  have : ∀ i, (I i).OrdConnected := fun i ↦ (hI i).2
  have : ∀ j, (J j).OrdConnected := fun j ↦ (hJ j).2
  have hfiber : ∀ S : Set R, Nonempty ({i : ι₁ // I i = S} ≃ {j : ι₂ // J j = S}) := by
    intro S
    by_cases hS : S.Nonempty ∧ S.OrdConnected
    · obtain ⟨t, ht⟩ := hS.1
      have hsub₁ : {i : ι₁ | I i = S} ⊆ {i : ι₁ | t ∈ I i} := fun _ hi ↦ by
        change t ∈ I _; rw [hi]; exact ht
      have hsub₂ : {j : ι₂ | J j = S} ⊆ {j : ι₂ | t ∈ J j} := fun _ hj ↦ by
        change t ∈ J _; rw [hj]; exact ht
      have hfin₁ : Finite {i : ι₁ // I i = S} :=
        ((finite_mem_of_iso_directSum V I e₁ t).subset hsub₁).to_subtype
      have hfin₂ : Finite {j : ι₂ // J j = S} :=
        ((finite_mem_of_iso_directSum V J e₂ t).subset hsub₂).to_subtype
      have hcard₁ := card_eq_intervalMultiplicity_of_iso_directSum V I (fun i ↦ (hI i).1) e₁
        hS.1 hS.2
      have hcard₂ := card_eq_intervalMultiplicity_of_iso_directSum V J (fun j ↦ (hJ j).1) e₂
        hS.1 hS.2
      have hcard : Nat.card {i : ι₁ // I i = S} = Nat.card {j : ι₂ // J j = S} :=
        hcard₁.trans hcard₂.symm
      cases nonempty_fintype {i : ι₁ // I i = S}
      cases nonempty_fintype {j : ι₂ // J j = S}
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
      exact ⟨Fintype.equivOfCardEq hcard⟩
    · have hE₁ : IsEmpty {i : ι₁ // I i = S} := ⟨fun ⟨i, hi⟩ ↦ hS (hi ▸ hI i)⟩
      have hE₂ : IsEmpty {j : ι₂ // J j = S} := ⟨fun ⟨j, hj⟩ ↦ hS (hj ▸ hJ j)⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
  let f : ∀ S : Set R, {i : ι₁ // I i = S} ≃ {j : ι₂ // J j = S} := fun S ↦ (hfiber S).some
  refine ⟨(Equiv.sigmaFiberEquiv I).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv J)), fun i ↦ ?_⟩
  exact (f (I i) ⟨i, rfl⟩).2

end LinearOrderUniqueness
end CategoryTheory.Preorder
