module

public import PaperLib.AlgebraicTopology.PersistentHomology.BarcodeDecomposition.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Crawley–Boevey Barcode Decomposition and Uniqueness of Interval Multiplicities

Proves Crawley–Boevey's theorem that every pointwise finite-dimensional persistence module over a
linear order admitting an order embedding into `ℝ` (in particular, `ℝ` and every subset
`R : Set ℝ`) decomposes as an indexed direct sum of interval persistence modules, and establishes
local finiteness and exact multiplicity uniqueness via `intervalMultiplicity`.

## Main declarations

- `CategoryTheory.Preorder.exists_iso_directSum_intervalModule_of_orderEmbedding_real`,
  `exists_iso_directSum_intervalModule_subtype_real`,
  `exists_iso_directSum_intervalModule_real`: Crawley–Boevey interval decomposition theorems.
- `CategoryTheory.Preorder.cutMultiplicity_congr_iso`,
  `CategoryTheory.Preorder.intervalMultiplicity_congr_iso`: isomorphism invariance of
  multiplicities.
- `CategoryTheory.Preorder.finite_mem_of_iso_directSum`,
  `CategoryTheory.Preorder.card_eq_intervalMultiplicity_of_iso_directSum`: local finiteness and
  uniqueness of interval multiplicities in any interval decomposition.
-/

@[expose] public section

open DirectSum Module Submodule
open PaperLib.CategoryTheory PaperLib.CategoryTheory.Preorder

namespace CategoryTheory.Preorder

universe u

/-! ### Zassenhaus two-flag basis lemma and Crawley–Boevey's theorem -/

section CrawleyBoevey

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

private lemma exists_antitone_coinitial {R : Type} [LinearOrder R] (emb : R ↪o ℝ) {S : Set R}
    {t₀ : R} (ht₀ : t₀ ∈ S) :
    ∃ s : ℕ → R, s 0 = t₀ ∧ Antitone s ∧ (∀ n, s n ∈ S) ∧ ∀ t ∈ S, ∃ n, s n ≤ t := by
  classical
  let mkSeq : ∀ x : ℕ → R, (∀ n, x n ∈ S) → ∃ s : ℕ → R, s 0 = t₀ ∧ Antitone s ∧
      (∀ n, s n ∈ S) ∧ ∀ n, s (n + 1) ≤ x n := fun x hx ↦
    ⟨Nat.rec t₀ (fun n prev ↦ min prev (x n)), rfl,
      monotone_nat_of_le_succ (α := Rᵒᵈ) (fun _ ↦ min_le_left _ _),
      fun n ↦ by induction n with | zero => exact ht₀ | succ n ih => exact min_rec' _ ih (hx n),
      fun _ ↦ min_le_right _ _⟩
  let E : Set ℝ := emb '' S
  by_cases hbdd : BddBelow E
  · by_cases haE : sInf E ∈ E
    · obtain ⟨m, hmS, hma⟩ := haE
      refine ⟨fun n ↦ match n with | 0 => t₀ | _ + 1 => m, rfl, fun i j hij ↦ ?_,
        fun n ↦ by cases n <;> assumption, fun t ht ↦
          ⟨1, emb.le_iff_le.mp (hma.symm ▸ csInf_le hbdd ⟨t, ht, rfl⟩)⟩⟩
      cases i <;> cases j
      · exact le_rfl
      · exact emb.le_iff_le.mp (hma.symm ▸ csInf_le hbdd ⟨t₀, ht₀, rfl⟩)
      · omega
      · exact le_rfl
    · have hch : ∀ n : ℕ, ∃ x ∈ S, emb x < sInf E + 1 / ((n : ℝ) + 1) := fun n ↦ by
        have hE : E.Nonempty := ⟨emb t₀, t₀, ht₀, rfl⟩
        obtain ⟨_, ⟨x, hxS, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hE
          (lt_add_of_pos_right (sInf E) (by positivity : (0 : ℝ) < 1 / (n + 1)))
        exact ⟨x, hxS, hy⟩
      choose x hxS hxb using hch; obtain ⟨s, hs0, hanti, hsS, hle⟩ := mkSeq x hxS
      refine ⟨s, hs0, hanti, hsS, fun t ht ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (lt_of_le_of_ne
        (csInf_le hbdd ⟨t, ht, rfl⟩) fun h ↦ haE ⟨t, ht, h.symm⟩))
      exact ⟨n + 1, (hle n).trans (emb.lt_iff_lt.mp ((hxb n).trans (by linarith))).le⟩
  · have hch : ∀ n : ℕ, ∃ x ∈ S, emb x < -(n : ℝ) := fun n ↦ by
      by_contra! hall; exact hbdd ⟨-(n : ℝ), fun _ ⟨x, hxS, hy⟩ ↦ hy ▸ hall x hxS⟩
    choose x hxS hxb using hch; obtain ⟨s, hs0, hanti, hsS, hle⟩ := mkSeq x hxS
    refine ⟨s, hs0, hanti, hsS, fun t _ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (-emb t)
    exact ⟨n + 1, (hle n).trans (emb.lt_iff_lt.mp ((hxb n).trans (by linarith))).le⟩

private lemma exists_compatible_cut_vectors {R : Type} [LinearOrder R] (emb : R ↪o ℝ)
    {k : Type u} [Field k] (V : Diagram R (ModuleCat.{u} k)) [IsPointwiseFiniteDimensional V]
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
  let S : Set R := {t : R | t ∈ J ∧ t ≤ t₀}
  obtain ⟨s₀, hs₀, hs_anti₀, hsS₀, hco₀⟩ := exists_antitone_coinitial emb (show t₀ ∈ S from
    ⟨ht₀, le_rfl⟩)
  let s : ℕ → R := fun n ↦ match n with | 0 => t₀ | n + 1 => s₀ (n + 1)
  have hs_anti : Antitone s := monotone_nat_of_le_succ (α := Rᵒᵈ) fun n ↦ by
    cases n with
    | zero => change s₀ 1 ≤ t₀; rw [← hs₀]; exact hs_anti₀ (Nat.zero_le 1)
    | succ n => exact hs_anti₀ (Nat.le_succ (n + 1))
  have hsS : ∀ n, s n ∈ S := fun n ↦ by
    cases n with | zero => exact ⟨ht₀, le_rfl⟩ | succ n => exact hsS₀ _
  have hcoinit : ∀ t ∈ S, ∃ n, s n ≤ t := fun t ht ↦ by
    obtain ⟨n, hn⟩ := hco₀ t ht
    cases n with | zero => rw [hs₀] at hn; exact ⟨0, hn⟩ | succ n => exact ⟨n + 1, hn⟩
  have hstep : ∀ n (y : Fin m → cutNum V C D (s n)),
      ∃ x : Fin m → cutNum V C D (s (n + 1)),
        ∀ r, (V.map (homOfLE (hs_anti (Nat.le_succ n)))).hom (x r).1 = (y r).1 := fun n y ↦ by
    have hsurj := map_cutNum_eq V (hsS (n + 1)).1 (hsS n).1 (hs_anti (Nat.le_succ n))
    choose x hx_mem hx_eq using fun r ↦ Submodule.mem_map.mp (by rw [hsurj]; exact (y r).2)
    exact ⟨fun r ↦ ⟨x r, hx_mem r⟩, hx_eq⟩
  let seq : ∀ n : ℕ, Fin m → cutNum V C D (s n) := Nat.rec v₀ (fun n prev ↦ (hstep n prev).choose)
  have hseq_le : ∀ {a b : ℕ} (hab : a ≤ b) r,
      (V.map (homOfLE (hs_anti hab))).hom (seq b r).1 = (seq a r).1 := by
    intro a b hab r; induction hab with
    | refl =>
      rw [Subsingleton.elim (homOfLE (hs_anti le_rfl)) (𝟙 (s a)), V.map_id, ModuleCat.hom_id,
        LinearMap.id_apply]
    | @step b hab ih =>
      rw [map_homOfLE_comp V (hs_anti (Nat.le_succ b)) (hs_anti hab), LinearMap.comp_apply,
        (hstep b (seq b)).choose_spec r, ih]
  let idx : ∀ (t : R), t ∈ J → t ≤ t₀ → ℕ := fun t ht ht₀' ↦ Nat.find (hcoinit t ⟨ht, ht₀'⟩)
  let v : ∀ (t : R), Fin m → V.obj t := fun t r ↦
    if ht : t ∈ J then
      if ht₀' : t ≤ t₀ then
        (V.map (homOfLE (Nat.find_spec (hcoinit t ⟨ht, ht₀'⟩)))).hom (seq (idx t ht ht₀') r).1
      else (V.map (homOfLE (le_of_not_ge ht₀'))).hom (v₀ r).1
    else 0
  have hv_mem : ∀ (t : R) (ht : t ∈ J) (r : Fin m), v t r ∈ cutNum V C D t := by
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
        have hn := Nat.find_min' (hcoinit t₂ ⟨ht₂, ht₂₀⟩)
          ((Nat.find_spec (hcoinit t₁ ⟨ht₁, ht₁₀⟩)).trans ht₁₂)
        rw [← LinearMap.comp_apply, ← map_homOfLE_comp V _ ht₁₂,
          map_homOfLE_comp V (hs_anti hn) (Nat.find_spec (hcoinit t₂ ⟨ht₂, ht₂₀⟩)),
          LinearMap.comp_apply, hseq_le hn r]
      · by_cases ht₁₀ : t₁ ≤ t₀
        · dsimp [v]; rw [dite_eq_left ht₁, dite_eq_left ht₂, dite_eq_left ht₁₀, dite_eq_right ht₂₀]
          rw [← LinearMap.comp_apply, ← map_homOfLE_comp V _ ht₁₂,
            map_homOfLE_comp V (hs_anti (Nat.zero_le (idx t₁ ht₁ ht₁₀))) (le_of_not_ge ht₂₀),
            LinearMap.comp_apply]
          exact congrArg (V.map (homOfLE (le_of_not_ge ht₂₀))).hom
            (hseq_le (Nat.zero_le (idx t₁ ht₁ ht₁₀)) r)
        · dsimp [v]; rw [dite_eq_left ht₁, dite_eq_left ht₂, dite_eq_right ht₁₀,
            dite_eq_right ht₂₀, ← LinearMap.comp_apply, ← map_homOfLE_comp V _ ht₁₂]
    · rw [hv_notMem t₂ ht₂ r]
      have ht₂D : t₂ ∉ D := fun ht₂D ↦ ht₂ ⟨fun ht₂C ↦ ht₁.1 (C.lower ht₁₂ ht₂C), ht₂D⟩
      exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp
        ((Submodule.mem_iInf _).mp (hv_mem t₁ ht₁ r).2 t₂) ⟨ht₂D, ht₁₂⟩)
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
    exact congrArg Submodule.Quotient.mk (Subtype.ext ((hv_t₀ r).symm.trans (hv_map hle ht r).symm))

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
    [Ring k] {ι : Type} [DecidableEq ι] (I : ι → Set P) [∀ e, (I e).OrdConnected] (t : P)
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

/-- **Crawley–Boevey's Theorem**: every pointwise finite-dimensional persistence module over a
linear order `R : Type` admitting an order embedding `emb : R ↪o ℝ` decomposes as a direct sum of
interval persistence modules. -/
theorem exists_iso_directSum_intervalModule_of_orderEmbedding_real
    {R : Type} [LinearOrder R] (emb : R ↪o ℝ) {k : Type u} [Field k]
    (V : Diagram R (ModuleCat.{u} k)) [IsPointwiseFiniteDimensional V] :
    ∃ (ι : Type) (I : ι → Set R) (hI : ∀ e, (I e).Nonempty ∧ (I e).OrdConnected),
      Nonempty (V ≅ directSumDiagram fun e ↦ let _ := (hI e).2; intervalModule k (I e)) := by
  classical
  let CutPair : Type := {p : LowerSet R × LowerSet R // p.1 < p.2}
  let ι : Type := Σ p : CutPair, Fin (cutMultiplicity V p.1.1 p.1.2)
  let I : ι → Set R := fun e ↦ (e.1.1.1ᶜ : Set R) ∩ e.1.1.2
  have hI : ∀ e, (I e).Nonempty ∧ (I e).OrdConnected := fun e ↦
    ⟨exists_mem_compl_inter_of_lt e.1.2,
     e.1.1.1.lower.compl.ordConnected.inter e.1.1.2.lower.ordConnected⟩
  let F : ι → Diagram R (ModuleCat.{u} k) := fun e ↦ let _ := (hI e).2; intervalModule k (I e)
  choose vec hvec_mem hvec_notMem hvec_map hvec_span using fun p : CutPair ↦
    exists_compatible_cut_vectors emb V p.1.1 p.1.2 p.2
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

/-- Specialization of Crawley–Boevey's theorem to any subtype `R : Set ℝ`. -/
theorem exists_iso_directSum_intervalModule_subtype_real (R : Set ℝ) {k : Type u} [Field k]
    (V : Diagram R (ModuleCat.{u} k)) [IsPointwiseFiniteDimensional V] :
    ∃ (ι : Type) (I : ι → Set R) (hI : ∀ e, (I e).Nonempty ∧ (I e).OrdConnected),
      Nonempty (V ≅ directSumDiagram fun e ↦ let _ := (hI e).2; intervalModule k (I e)) :=
  exists_iso_directSum_intervalModule_of_orderEmbedding_real (OrderEmbedding.subtype (· ∈ R)) V

/-- Specialization of Crawley–Boevey's theorem to `ℝ`. -/
theorem exists_iso_directSum_intervalModule_real {k : Type u} [Field k]
    (V : Diagram ℝ (ModuleCat.{u} k)) [IsPointwiseFiniteDimensional V] :
    ∃ (ι : Type) (I : ι → Set ℝ) (hI : ∀ e, (I e).Nonempty ∧ (I e).OrdConnected),
      Nonempty (V ≅ directSumDiagram fun e ↦ let _ := (hI e).2; intervalModule k (I e)) :=
  exists_iso_directSum_intervalModule_of_orderEmbedding_real (RelEmbedding.refl (· ≤ ·)) V

end CrawleyBoevey

/-! ### Uniqueness of interval multiplicities in barcode decompositions -/

section MultiplicityUniqueness

private noncomputable def subquotientMapEquiv {k : Type u} [Field k] {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂] (φ : W₁ ≃ₗ[k] W₂)
    {A₁ B₁ : Submodule k W₁} {A₂ B₂ : Submodule k W₂} (hBA : B₁ ≤ A₁)
    (hA : A₁.map φ.toLinearMap = A₂) (hB : B₁.map φ.toLinearMap = B₂) :
    (↥A₁ ⧸ B₁.comap A₁.subtype) ≃ₗ[k] (↥A₂ ⧸ B₂.comap A₂.subtype) := by
  let eA : ↥A₁ ≃ₗ[k] ↥A₂ :=
    (Submodule.equivMapOfInjective φ.toLinearMap φ.injective A₁).trans (LinearEquiv.ofEq _ _ hA)
  have heA : ∀ z : ↥A₁, (eA z : W₂) = φ z.1 := fun _ ↦ rfl
  refine Submodule.Quotient.equiv _ _ eA ?_
  ext ⟨y, hy⟩; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, hxA⟩, hxB, heq⟩
    exact hB ▸ Submodule.mem_map.mpr ⟨x, hxB, (heA ⟨x, hxA⟩).symm.trans (congrArg Subtype.val heq)⟩
  · intro hyB; obtain ⟨x, hxB, hxy⟩ := Submodule.mem_map.mp (hB.symm ▸ hyB)
    exact ⟨⟨x, hBA hxB⟩, hxB, Subtype.ext ((heA ⟨x, hBA hxB⟩).trans hxy)⟩

/-- Cut multiplicities are invariant under natural isomorphism of persistence modules. -/
theorem cutMultiplicity_congr_iso {R : Type*} [LinearOrder R] {k : Type u} [Field k]
    {M N : Diagram R (ModuleCat.{u} k)} (e : M ≅ N) (C D : LowerSet R) :
    cutMultiplicity M C D = cutMultiplicity N C D := by
  classical
  by_cases hCD : C < D
  · rw [cutMultiplicity_def, dite_eq_left hCD, cutMultiplicity_def, dite_eq_left hCD]
    set t := (exists_mem_compl_inter_of_lt hCD).choose
    let φ : M.obj t ≃ₗ[k] N.obj t := (e.app t).toLinearEquiv
    have hran : ∀ (s : R) (hs : s ≤ t),
        (LinearMap.range (M.map (homOfLE hs)).hom).map φ.toLinearMap =
          LinearMap.range (N.map (homOfLE hs)).hom := fun s hs ↦ by
      rw [← LinearMap.range_comp]
      have hnat : φ.toLinearMap.comp (M.map (homOfLE hs)).hom =
          (N.map (homOfLE hs)).hom.comp (e.app s).toLinearEquiv.toLinearMap := by
        ext x; exact congrArg (fun m : M.obj s ⟶ N.obj t ↦ m.hom x)
          (e.hom.naturality (homOfLE hs))
      rw [hnat]; exact LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.mpr (e.app s).toLinearEquiv.surjective)
    have hker : ∀ (u : R) (hu : t ≤ u),
        (LinearMap.ker (M.map (homOfLE hu)).hom).map φ.toLinearMap =
          LinearMap.ker (N.map (homOfLE hu)).hom := fun u hu ↦ by
      ext y; simp only [Submodule.mem_map, LinearMap.mem_ker]
      refine ⟨?_, fun hy ↦ ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩⟩
      · rintro ⟨x, hx, rfl⟩
        have hnat := congrArg (fun m : M.obj t ⟶ N.obj u ↦ m.hom x) (e.hom.naturality (homOfLE hu))
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
        change (e.hom.app u).hom ((M.map (homOfLE hu)).hom x) =
          (N.map (homOfLE hu)).hom (φ.toLinearMap x) at hnat
        rw [← hnat, hx, map_zero]
      · apply (e.app u).toLinearEquiv.injective; rw [map_zero]
        have hnat := congrArg (fun m : M.obj t ⟶ N.obj u ↦ m.hom (φ.symm y))
          (e.hom.naturality (homOfLE hu))
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
        change (e.app u).toLinearEquiv ((M.map (homOfLE hu)).hom (φ.symm y)) =
          (N.map (homOfLE hu)).hom (φ (φ.symm y)) at hnat
        rw [hnat, φ.apply_symm_apply, hy]
    have himM : (imBelowMinus M C t).map φ.toLinearMap = imBelowMinus N C t := by
      simp only [imBelowMinus_def, Submodule.map_iSup, hran]
    have himP : (imBelowPlus M C t).map φ.toLinearMap = imBelowPlus N C t := by
      rw [imBelowPlus_def, Submodule.map_iInf_of_ker_le φ.surjective (by simp)]
      simp only [Submodule.map_iInf_of_ker_le φ.surjective (by simp), hran]; rfl
    have hkerM : (kerAboveMinus M D t).map φ.toLinearMap = kerAboveMinus N D t := by
      simp only [kerAboveMinus_def, Submodule.map_iSup, hker]
    have hkerP : (kerAbovePlus M D t).map φ.toLinearMap = kerAbovePlus N D t := by
      rw [kerAbovePlus_def, Submodule.map_iInf_of_ker_le φ.surjective (by simp)]
      simp only [Submodule.map_iInf_of_ker_le φ.surjective (by simp), hker]; rfl
    have hnum : (cutNum M C D t).map φ.toLinearMap = cutNum N C D t := by
      rw [cutNum_def, Submodule.map_inf _ φ.injective, himP, hkerP]; rfl
    have hden : (cutDen M C D t).map φ.toLinearMap = cutDen N C D t := by
      rw [cutDen_def, Submodule.map_sup, Submodule.map_inf _ φ.injective,
        Submodule.map_inf _ φ.injective, himM, hkerP, himP, hkerM]; rfl
    exact (subquotientMapEquiv φ (cutDen_le_cutNum M C D t) hnum hden).finrank_eq
  · rw [cutMultiplicity_def, dite_eq_right hCD, cutMultiplicity_def, dite_eq_right hCD]

/-- Interval multiplicities are invariant under natural isomorphism of persistence modules. -/
theorem intervalMultiplicity_congr_iso {R : Type*} [LinearOrder R] {k : Type u} [Field k]
    {M N : Diagram R (ModuleCat.{u} k)} (e : M ≅ N) (J : Set R) :
    intervalMultiplicity M J = intervalMultiplicity N J := cutMultiplicity_congr_iso e _ _

/-- In any interval-module decomposition `V ≅ ⨁ i, k_{I i}` of a pointwise finite-dimensional
persistence module, only finitely many intervals `I i` contain a given parameter `t`. -/
theorem finite_mem_of_iso_directSum {P : Type*} [Preorder P] {k : Type u} [Field k]
    (V : Diagram P (ModuleCat.{u} k)) [IsPointwiseFiniteDimensional V] {ι : Type u}
    (I : ι → Set P) [∀ i, (I i).OrdConnected]
    (e : V ≅ directSumDiagram fun i ↦ intervalModule k (I i)) (t : P) :
    {i : ι | t ∈ I i}.Finite := by
  classical
  have hfin : Module.Finite k ((directSumDiagram fun i ↦ intervalModule k (I i)).obj t) :=
    Module.Finite.equiv (e.app t).toLinearEquiv
  let S := {i : ι | t ∈ I i}
  let b : S → (⨁ j : ι, ((intervalModule k (I j)).obj t : Type u)) := fun i ↦
    DirectSum.lof k ι (fun j ↦ ((intervalModule k (I j)).obj t : Type u)) i.1
      ((@intervalModuleObjLinearEquiv P _ k _ (I i.1) _ t i.2).symm 1)
  have hb : LinearIndependent k b := by
    refine linearIndependent_iff'.mpr fun s g hsum j hj ↦ ?_
    have hcomp := congrArg (DirectSum.component k ι
      (fun r ↦ ((intervalModule k (I r)).obj t : Type u)) j.1) hsum
    rw [map_sum, map_zero, Finset.sum_eq_single j] at hcomp
    · rw [map_smul, DirectSum.component.lof_self] at hcomp
      have h1 := congrArg (@intervalModuleObjLinearEquiv P _ k _ (I j.1) _ t j.2) hcomp
      simpa [map_smul, map_zero] using h1
    · intro i' _ hi'; have hne : i'.1 ≠ j.1 := fun h ↦ hi' (Subtype.ext h)
      rw [map_smul, DirectSum.component.of, dite_eq_right hne, smul_zero]
    · intro hjn; exact (hjn hj).elim
  by_contra hinf
  exact @Module.Finite.not_linearIndependent_of_infinite k _ _ _ _ hfin _ S
    (Set.Infinite.to_subtype hinf) b hb

private def coordSub {St : Type*} {k : Type u} [Semiring k] (P : St → Prop) :
    Submodule k (St →₀ k) where
  carrier := {f : St →₀ k | ∀ i, f i ≠ 0 → P i}
  zero_mem' := fun _ hi ↦ (hi rfl).elim
  add_mem' := fun hf hg i hfg ↦ by
    by_contra hP
    exact hfg (by simp [not_not.mp fun h ↦ hP (hf i h), not_not.mp fun h ↦ hP (hg i h)])
  smul_mem' := fun _ _ hf i hcf ↦ hf i fun hfi ↦ hcf (by simp [hfi])

private lemma coordSub_inf {St : Type*} {k : Type u} [Semiring k] (P Q : St → Prop) :
    (coordSub P : Submodule k (St →₀ k)) ⊓ coordSub Q = coordSub (fun i ↦ P i ∧ Q i) := by
  ext f; exact ⟨fun ⟨h1, h2⟩ i hi ↦ ⟨h1 i hi, h2 i hi⟩,
    fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩⟩

private lemma coordSub_sup {St : Type*} {k : Type u} [Ring k] (P Q : St → Prop) :
    (coordSub P : Submodule k (St →₀ k)) ⊔ coordSub Q = coordSub (fun i ↦ P i ∨ Q i) := by
  classical
  refine le_antisymm (sup_le (fun f hf i hi ↦ .inl (hf i hi))
      (fun f hf i hi ↦ .inr (hf i hi))) fun f hf ↦ ?_
  have hf1 : f.filter P ∈ coordSub P := fun i hi ↦ by
    by_contra hP; exact hi (by simp [hP])
  have hf2 : f.filter (fun i ↦ ¬ P i) ∈ coordSub Q := fun i hi ↦ by
    by_cases hP : P i
    · exact (hi (by rw [Finsupp.filter_apply]; exact ite_eq_right (not_not.mpr hP))).elim
    · have hfi : f i ≠ 0 := fun h0 ↦ hi (by rw [Finsupp.filter_apply, h0]; simp)
      exact (hf i hfi).elim (fun h ↦ (hP h).elim) id
  have hsum : f.filter P + f.filter (fun i ↦ ¬ P i) = f := by
    ext i; rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply]
    by_cases hP : P i
    · rw [ite_eq_left hP, ite_eq_right (not_not.mpr hP), add_zero]
    · rw [ite_eq_right hP, ite_eq_left hP, zero_add]
  exact hsum ▸ Submodule.add_mem_sup hf1 hf2

private lemma coordSub_iSup {St : Type*} {α : Type*} {k : Type u} [Ring k] (P : α → St → Prop) :
    ⨆ a : α, (coordSub (P a) : Submodule k (St →₀ k)) = coordSub (fun i ↦ ∃ a, P a i) := by
  refine le_antisymm (iSup_le fun a f hf i hi ↦ ⟨a, hf i hi⟩) fun f hf ↦ ?_
  rw [← Finsupp.sum_single f]; refine Submodule.sum_mem _ fun i hi ↦ ?_
  obtain ⟨a, ha⟩ := hf i (Finsupp.mem_support_iff.mp hi)
  exact Submodule.mem_iSup_of_mem a fun j hj ↦
    (eq_or_ne i j).elim (fun h ↦ h ▸ ha) fun h ↦ (hj (Finsupp.single_eq_of_ne h.symm)).elim

private lemma coordSub_iInf {St : Type*} {α : Type*} {k : Type u} [Semiring k] (P : α → St → Prop) :
    ⨅ a : α, (coordSub (P a) : Submodule k (St →₀ k)) = coordSub (fun i ↦ ∀ a, P a i) := by
  ext f; simp only [Submodule.mem_iInf]; exact ⟨fun h i hi a ↦ h a i hi, fun h a i hi ↦ h i hi a⟩

/-- **Uniqueness of Interval Multiplicities**: in any interval-module decomposition
`V ≅ ⨁ i, k_{I i}` of a pointwise finite-dimensional persistence module over a linear order `R`,
the number of summands supporting a nonempty order-convex interval `J` equals
`intervalMultiplicity V J`. -/
theorem card_eq_intervalMultiplicity_of_iso_directSum {R : Type*} [LinearOrder R] {k : Type u}
    [Field k] (V : Diagram R (ModuleCat.{u} k)) [IsPointwiseFiniteDimensional V] {ι : Type u}
    (I : ι → Set R) (hne : ∀ i, (I i).Nonempty) [∀ i, (I i).OrdConnected]
    (e : V ≅ directSumDiagram fun i ↦ intervalModule k (I i))
    {J : Set R} (hJne : J.Nonempty) (hJord : J.OrdConnected) :
    Nat.card {i : ι // I i = J} = intervalMultiplicity V J := by
  classical
  let M := directSumDiagram fun i ↦ intervalModule k (I i)
  have hfinM : IsPointwiseFiniteDimensional M := IsPointwiseFiniteDimensional.of_iso e
  obtain ⟨t₀, ht₀⟩ := hJne; let C := intervalLowerCut J; let D := intervalUpperCut J
  have ht₀CD : t₀ ∈ (Cᶜ : Set R) ∩ D :=
    (compl_intervalLowerCut_inter_intervalUpperCut ⟨t₀, ht₀⟩ hJord).symm ▸ ht₀
  rw [intervalMultiplicity_congr_iso e J, intervalMultiplicity_eq_finrank M ⟨t₀, ht₀⟩ hJord ht₀]
  let St := {i : ι // t₀ ∈ I i}; have : Fintype St := (finite_mem_of_iso_directSum V I e t₀).fintype
  let e₀ : M.obj t₀ ≃ₗ[k] (St →₀ k) := directSumIntervalObjEquiv I t₀
  have he₀ : ∀ (y : ⨁ i : ι, ((intervalModule k (I i)).obj t₀ : Type u)) (j : St),
      e₀ y j = (@intervalModuleObjLinearEquiv R _ k _ (I j.1) _ t₀ j.2) (y j.1) := fun _ _ ↦ rfl
  have hran : ∀ (s : R) (hst : s ≤ t₀),
      (LinearMap.range (M.map (homOfLE hst)).hom).map e₀.toLinearMap =
        coordSub (fun i : St ↦ s ∈ I i.1) := fun s hst ↦ by
    ext f; simp only [Submodule.mem_map, LinearMap.mem_range]; refine ⟨?_, fun hf ↦ ?_⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩ i hi; by_contra hns; apply hi
      have hzero : (intervalModule k (I i.1)).map (homOfLE hst) = 0 :=
        @intervalModule_map_eq_zero_of_notMem_left R _ k _ (I i.1) _ s t₀ (homOfLE hst) hns
      let x₀ : ⨁ j : ι, ((intervalModule k (I j)).obj s : Type u) := x
      change e₀ ((DirectSum.lmap fun j ↦ ((intervalModule k (I j)).map (homOfLE hst)).hom) x₀) i = 0
      rw [he₀, DirectSum.lmap_apply, hzero, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
    · let x₀ : ⨁ j : ι, ((intervalModule k (I j)).obj s : Type u) := ∑ i : St,
          if hsi : s ∈ I i.1 then f i • DirectSum.lof k ι
            (fun j ↦ ((intervalModule k (I j)).obj s : Type u)) i.1
            ((@intervalModuleObjLinearEquiv R _ k _ (I i.1) _ s hsi).symm 1) else 0
      let x : M.obj s := x₀
      refine ⟨(M.map (homOfLE hst)).hom x, ⟨x, rfl⟩, ?_⟩; ext j
      change e₀ ((DirectSum.lmap fun r ↦ ((intervalModule k (I r)).map (homOfLE hst)).hom) x₀) j =
        f j
      rw [he₀]; dsimp [x₀]; rw [DirectSum.apply_eq_component k, map_sum, Finset.sum_eq_single j]
      · by_cases hsj : s ∈ I j.1
        · rw [dite_eq_left hsj, map_smul, DirectSum.component.lof_self,
            map_smul, map_smul, intervalModuleObjLinearEquiv_map_apply k (homOfLE hst) hsj j.2,
            LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
        · rw [dite_eq_right hsj, map_zero, map_zero, map_zero]
          exact (not_not.mp fun h ↦ hsj (hf j h)).symm
      · intro i _ hij; have hne_ij : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
        split_ifs with hsi
        · rw [map_smul, DirectSum.component.of, dite_eq_right hne_ij, smul_zero]
        · rfl
      · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hker : ∀ (u : R) (htu : t₀ ≤ u),
      (LinearMap.ker (M.map (homOfLE htu)).hom).map e₀.toLinearMap =
        coordSub (fun i : St ↦ u ∉ I i.1) := fun u htu ↦ by
    ext f; simp only [Submodule.mem_map, LinearMap.mem_ker]; refine ⟨?_, fun hf ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩ i hi hu
      let x₀ : ⨁ r : ι, ((intervalModule k (I r)).obj t₀ : Type u) := x
      have hx' : (DirectSum.lmap fun r ↦ ((intervalModule k (I r)).map (homOfLE htu)).hom) x₀ = 0 :=
        hx
      have hcomp := congrArg (fun z : ⨁ r : ι, ((intervalModule k (I r)).obj u : Type u) ↦ z i.1)
        hx'
      rw [DirectSum.lmap_apply, DFinsupp.zero_apply] at hcomp
      have h0 : (@intervalModuleObjLinearEquiv R _ k _ (I i.1) _ u hu)
          (((intervalModule k (I i.1)).map (homOfLE htu)).hom (x₀ i.1)) = 0 := by
        rw [hcomp, map_zero]
      rw [intervalModuleObjLinearEquiv_map_apply k (homOfLE htu) i.2 hu] at h0
      exact hi (by change e₀ x₀ i = 0; rw [he₀]; exact h0)
    · refine ⟨e₀.symm f, ?_, e₀.apply_symm_apply f⟩
      let y₀ : ⨁ r : ι, ((intervalModule k (I r)).obj t₀ : Type u) := e₀.symm f
      change (DirectSum.lmap fun r ↦ ((intervalModule k (I r)).map (homOfLE htu)).hom) y₀ = 0
      apply DirectSum.ext_component k; intro r; rw [map_zero]
      change ((intervalModule k (I r)).map (homOfLE htu)).hom (y₀ r) = 0
      by_cases hur : u ∈ I r
      · by_cases htr : t₀ ∈ I r
        · have hf0 : f ⟨r, htr⟩ = 0 := not_not.mp fun h ↦ hf ⟨r, htr⟩ h hur
          have hx0 : y₀ r = 0 := by
            have := congrArg (fun g : St →₀ k ↦ g ⟨r, htr⟩) (e₀.apply_symm_apply f)
            change e₀ y₀ ⟨r, htr⟩ = f ⟨r, htr⟩ at this
            rw [he₀, hf0] at this
            exact (@intervalModuleObjLinearEquiv R _ k _ (I r) _ t₀ htr).injective
              (this.trans (map_zero _).symm)
          rw [hx0, map_zero]
        · have : Subsingleton ((intervalModule k (I r)).obj t₀) :=
            subsingleton_intervalModule_obj_of_notMem k htr
          rw [Subsingleton.elim (y₀ r) 0, map_zero]
      · rw [@intervalModule_map_eq_zero_of_notMem_right R _ k _ (I r) _ t₀ u (homOfLE htu) hur,
          ModuleCat.hom_zero, LinearMap.zero_apply]
  have htotal : ∀ C₁ C₂ : LowerSet R, C₁ ≤ C₂ ∨ C₂ ≤ C₁ := fun C₁ C₂ ↦ by
    by_contra! h; exact lt_asymm h.1 h.2
  have himM : (imBelowMinus M C t₀).map e₀.toLinearMap =
      coordSub (fun i : St ↦ intervalLowerCut (I i.1) < C) := by
    have hran_sub : ∀ s : {s : R // s ∈ C ∧ s ≤ t₀},
        (LinearMap.range (M.map (homOfLE s.2.2)).hom).map e₀.toLinearMap =
          coordSub (fun i : St ↦ s.1 ∈ I i.1) := fun s ↦ hran s.1 s.2.2
    rw [imBelowMinus_def, iSup_subtype', Submodule.map_iSup]
    simp_rw [hran_sub, coordSub_iSup]
    refine congrArg coordSub (funext fun i ↦ propext ⟨?_, fun hlt ↦ ?_⟩)
    · rintro ⟨⟨s, hsC, _⟩, hsI⟩
      exact (htotal _ C).elim (fun hle ↦ lt_of_le_of_ne hle fun heq ↦ by
        rw [← heq] at hsC; exact (hsC _ hsI).false) fun hle ↦ (hle hsC _ hsI).false.elim
    · obtain ⟨s, hsC, hsI⟩ := Set.exists_of_ssubset (LowerSet.coe_ssubset_coe.mpr hlt)
      have hst : s ≤ t₀ := le_of_not_gt fun hgt ↦ ht₀CD.1 (C.lower hgt.le hsC)
      rw [SetLike.mem_coe, mem_intervalLowerCut_iff] at hsI; push Not at hsI
      obtain ⟨y, hyI, hys⟩ := hsI
      exact ⟨⟨s, hsC, hst⟩, (inferInstance : (I i.1).OrdConnected).out hyI i.2 ⟨hys, hst⟩⟩
  have himP : (imBelowPlus M C t₀).map e₀.toLinearMap =
      coordSub (fun i : St ↦ intervalLowerCut (I i.1) ≤ C) := by
    have hran_sub : ∀ s : {s : R // s ∉ C ∧ s ≤ t₀},
        (LinearMap.range (M.map (homOfLE s.2.2)).hom).map e₀.toLinearMap =
          coordSub (fun i : St ↦ s.1 ∈ I i.1) := fun s ↦ hran s.1 s.2.2
    rw [imBelowPlus_def, iInf_subtype', Submodule.map_iInf_of_ker_le e₀.surjective (by simp)]
    simp_rw [hran_sub, coordSub_iInf]
    refine congrArg coordSub (funext fun i ↦ propext ⟨fun h ↦ ?_, fun hle ⟨s, hsC, hst⟩ ↦ ?_⟩)
    · by_cases heq : intervalLowerCut (I i.1) = C
      · exact heq.le
      · exact (htotal _ C).elim id fun hle ↦ False.elim (by
          obtain ⟨s, hsI, hsC⟩ := Set.exists_of_ssubset
            (LowerSet.coe_ssubset_coe.mpr (lt_of_le_of_ne hle (Ne.symm heq)))
          exact (hsI _ (h ⟨s, hsC, (hsI _ i.2).le⟩)).false)
    · have hsI : s ∉ intervalLowerCut (I i.1) := fun h ↦ hsC (hle h)
      rw [mem_intervalLowerCut_iff] at hsI; push Not at hsI
      obtain ⟨y, hyI, hys⟩ := hsI
      exact (inferInstance : (I i.1).OrdConnected).out hyI i.2 ⟨hys, hst⟩
  have hkerM : (kerAboveMinus M D t₀).map e₀.toLinearMap =
      coordSub (fun i : St ↦ intervalUpperCut (I i.1) < D) := by
    have hker_sub : ∀ u : {u : R // u ∈ D ∧ t₀ ≤ u},
        (LinearMap.ker (M.map (homOfLE u.2.2)).hom).map e₀.toLinearMap =
          coordSub (fun i : St ↦ u.1 ∉ I i.1) := fun u ↦ hker u.1 u.2.2
    rw [kerAboveMinus_def, iSup_subtype', Submodule.map_iSup]
    simp_rw [hker_sub, coordSub_iSup]
    refine congrArg coordSub (funext fun i ↦ propext ⟨?_, fun hlt ↦ ?_⟩)
    · rintro ⟨⟨u, huD, htu⟩, huI⟩
      exact (htotal _ D).elim (fun hle ↦ lt_of_le_of_ne hle fun heq ↦ huI (by
        rw [← heq] at huD; obtain ⟨y, hy, huy⟩ := huD
        exact (inferInstance : (I i.1).OrdConnected).out i.2 hy ⟨htu, huy⟩)) fun hle ↦ by
        obtain ⟨y, hy, huy⟩ := hle huD
        exact (huI ((inferInstance : (I i.1).OrdConnected).out i.2 hy ⟨htu, huy⟩)).elim
    · obtain ⟨u, huD, huI⟩ := Set.exists_of_ssubset (LowerSet.coe_ssubset_coe.mpr hlt)
      exact ⟨⟨u, huD, le_of_not_gt fun hgt ↦ huI ⟨t₀, i.2, hgt.le⟩⟩, fun hu ↦ huI ⟨u, hu, le_rfl⟩⟩
  have hkerP : (kerAbovePlus M D t₀).map e₀.toLinearMap =
      coordSub (fun i : St ↦ intervalUpperCut (I i.1) ≤ D) := by
    have hker_sub : ∀ u : {u : R // u ∉ D ∧ t₀ ≤ u},
        (LinearMap.ker (M.map (homOfLE u.2.2)).hom).map e₀.toLinearMap =
          coordSub (fun i : St ↦ u.1 ∉ I i.1) := fun u ↦ hker u.1 u.2.2
    rw [kerAbovePlus_def, iInf_subtype', Submodule.map_iInf_of_ker_le e₀.surjective (by simp)]
    simp_rw [hker_sub, coordSub_iInf]
    refine congrArg coordSub (funext fun i ↦ propext ⟨fun h ↦ ?_, fun hle ⟨u, huD, _⟩ huI ↦
      huD (hle ⟨u, huI, le_rfl⟩)⟩)
    by_cases heq : intervalUpperCut (I i.1) = D
    · exact heq.le
    · exact (htotal _ D).elim id fun hle ↦ False.elim (by
        obtain ⟨u, ⟨y, hyI, huy⟩, huD⟩ := Set.exists_of_ssubset
          (LowerSet.coe_ssubset_coe.mpr (lt_of_le_of_ne hle (Ne.symm heq)))
        have htu : t₀ ≤ u := le_of_not_gt fun hgt ↦ huD (D.lower hgt.le ht₀CD.2)
        exact h ⟨u, huD, htu⟩ ((inferInstance : (I i.1).OrdConnected).out i.2 hyI ⟨htu, huy⟩))
  have hnum : (cutNum M C D t₀).map e₀.toLinearMap =
      coordSub (fun i : St ↦ intervalLowerCut (I i.1) ≤ C ∧ intervalUpperCut (I i.1) ≤ D) := by
    rw [cutNum_def, Submodule.map_inf _ e₀.injective, himP, hkerP, coordSub_inf]
  have hden : (cutDen M C D t₀).map e₀.toLinearMap = coordSub (fun i : St ↦
      (intervalLowerCut (I i.1) < C ∧ intervalUpperCut (I i.1) ≤ D) ∨
      (intervalLowerCut (I i.1) ≤ C ∧ intervalUpperCut (I i.1) < D)) := by
    rw [cutDen_def, Submodule.map_sup, Submodule.map_inf _ e₀.injective,
      Submodule.map_inf _ e₀.injective, himM, hkerP, himP, hkerM, coordSub_inf, coordSub_inf,
      coordSub_sup]
  let P₁ : St → Prop := fun i ↦ intervalLowerCut (I i.1) ≤ C ∧ intervalUpperCut (I i.1) ≤ D
  let Q₁ : St → Prop := fun i ↦ (intervalLowerCut (I i.1) < C ∧ intervalUpperCut (I i.1) ≤ D) ∨
    (intervalLowerCut (I i.1) ≤ C ∧ intervalUpperCut (I i.1) < D)
  let R₁ : Set St := {i : St | P₁ i ∧ ¬ Q₁ i}
  let ψ : coordSub P₁ →ₗ[k] (R₁ →₀ k) :=
    (Finsupp.lsubtypeDomain (M := k) (R := k) R₁).comp (coordSub P₁).subtype
  have hsurj : Function.Surjective ψ := fun g ↦
    ⟨⟨g.extendDomain, fun i hi ↦ by
      by_cases hR : i ∈ R₁
      · exact hR.1
      · exfalso; apply hi; rw [Finsupp.extendDomain_apply]; simp [hR]⟩,
      by ext ⟨i, hi⟩; simp [ψ, Finsupp.lsubtypeDomain_apply]⟩
  have hkerψ : LinearMap.ker ψ = (coordSub Q₁).comap (coordSub P₁).subtype := by
    ext ⟨f, hf⟩; simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, ψ,
      LinearMap.comp_apply, Finsupp.lsubtypeDomain_apply]
    refine ⟨fun h0 i hi ↦ ?_, fun hQ ↦ ?_⟩
    · by_contra hQi; exact hi (congrArg (fun g : R₁ →₀ k ↦ g ⟨i, hf i hi, hQi⟩) h0)
    · ext ⟨i, _, hQi⟩; simp only [Finsupp.subtypeDomain_apply, Finsupp.zero_apply]
      by_contra hfi; exact hQi (hQ i hfi)
  have hequiv : cutSubquotient M C D t₀ ≃ₗ[k] (R₁ →₀ k) :=
    (subquotientMapEquiv e₀ (cutDen_le_cutNum M C D t₀) hnum hden).trans
      ((Submodule.quotEquivOfEq _ _ hkerψ).symm.trans (ψ.quotKerEquivOfSurjective hsurj))
  have hfin_eq : Module.finrank k (cutSubquotient M C D t₀) = Fintype.card R₁ := by
    rw [hequiv.finrank_eq, (Finsupp.linearEquivFunOnFinite k k R₁).finrank_eq,
      Module.finrank_fintype_fun_eq_card]
  have hR₁_equiv : R₁ ≃ {i : ι // I i = J} :=
    { toFun := fun x ↦ ⟨x.1.1, by
        let i := x.1.1; have hPi := x.2.1; have hQi := x.2.2
        have hCi : intervalLowerCut (I i) = C := le_antisymm hPi.1 (by
          by_contra hnot; exact hQi (.inl ⟨lt_of_le_of_ne hPi.1 (fun h ↦ hnot h.ge), hPi.2⟩))
        have hDi : intervalUpperCut (I i) = D := le_antisymm hPi.2 (by
          by_contra hnot; exact hQi (.inr ⟨hPi.1, lt_of_le_of_ne hPi.2 (fun h ↦ hnot h.ge)⟩))
        calc I i = ((intervalLowerCut (I i) : Set R)ᶜ ∩ intervalUpperCut (I i)) :=
              (compl_intervalLowerCut_inter_intervalUpperCut (hne i) inferInstance).symm
          _ = ((Cᶜ : Set R) ∩ D) := by rw [hCi, hDi]
          _ = J := compl_intervalLowerCut_inter_intervalUpperCut ⟨t₀, ht₀⟩ hJord⟩
      invFun := fun ⟨i, hij⟩ ↦ ⟨⟨i, hij.symm ▸ ht₀⟩, ⟨by simp [C, hij], by simp [D, hij]⟩,
        by simp [Q₁, C, D, hij]⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [hfin_eq, ← Nat.card_eq_fintype_card, Nat.card_congr hR₁_equiv]

end MultiplicityUniqueness
end CategoryTheory.Preorder
