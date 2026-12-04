/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.FiniteSimpleGroup.ArcTransitiveGraph
public import PaperLib.GroupTheory.FiniteSimpleGroup.PraegerBurnsideSocle

import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle

/-!
# Holomorph Compound and Compound Diagonal Cases in Quasiprimitive $2$-Arc-Transitive Graphs

This module provides connected-graph neighborhood and Cayley generation lemmas, and rules out
the holomorph compound ($\mathrm{HC}$) and compound diagonal ($\mathrm{CD}$) O'Nan–Scott cases
for finite connected quasiprimitive $(G, 2)$-arc-transitive graphs via Burnside's $2$-transitive
socle theorem (`PraegerSocle.not_isMultiplyPretransitive_two_of_compound_minNormal`).

## Main declarations

- `PaperLib.PraegerSocle.nontrivial_neighborSet_of_connected`: every vertex of a finite connected
  vertex-transitive graph on $|V| \ge 3$ vertices has at least two neighbors.
- `PaperLib.PraegerSocle.closure_cayley_neighborSet_eq_top`: the Cayley connection set of a regular
  automorphism subgroup of a connected graph generates the subgroup.
- `PaperLib.PraegerSocle.not_two_minNormal_compound_of_twoArc`: rules out $\mathrm{HC}$.
- `PaperLib.PraegerSocle.not_single_minNormal_diag_compound_of_twoArc`: rules out $\mathrm{CD}$.
-/

public section

open PraegerSocle

namespace PaperLib.PraegerSocle

/-! ### 1. Connected-graph neighborhood and Cayley generation helpers -/

section GraphHelpers

variable {V : Type*} {Γ : SimpleGraph V} {G : Subgroup (Γ ≃g Γ)}

private lemma autSub_smul_eq (g : G) (v : V) : g • v = g.1 v := rfl

/-- In a finite connected vertex-transitive graph on $|V| \ge 3$ vertices, every vertex has
at least two neighbors. -/
theorem nontrivial_neighborSet_of_connected [Finite V] (hconn : Γ.Connected)
    (hcard : 3 ≤ Nat.card V) [hTrans : MulAction.IsPretransitive G V] (v₀ : V) :
    Nontrivial (Γ.neighborSet v₀) := by
  have hNontrivV : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u₀, hu₀⟩ := exists_ne v₀
  obtain ⟨p⟩ := hconn.preconnected v₀ u₀
  have hexNbr : ∃ w₁ : V, Γ.Adj v₀ w₁ := by
    cases p with
    | nil => exact False.elim (hu₀ rfl)
    | @cons _ w₁ _ hadj _ => exact ⟨w₁, hadj⟩
  obtain ⟨w₁, hw₁⟩ := hexNbr
  by_contra hNotNT
  have hSub : Subsingleton (Γ.neighborSet v₀) := not_nontrivial_iff_subsingleton.mp hNotNT
  have hUniqV₀ : ∀ x : V, Γ.Adj v₀ x → x = w₁ := fun x hx ↦
    congrArg Subtype.val (hSub.elim ⟨x, hx⟩ ⟨w₁, hw₁⟩)
  have hUniqAll : ∀ a b c : V, Γ.Adj a b → Γ.Adj a c → b = c := fun a b c hab hac ↦ by
    obtain ⟨g, hg⟩ := hTrans.exists_smul_eq a v₀
    have hg1 : g.1 a = v₀ := hg
    have hgb : Γ.Adj v₀ (g.1 b) := by rw [← hg1]; exact g.1.map_rel_iff.mpr hab
    have hgc : Γ.Adj v₀ (g.1 c) := by rw [← hg1]; exact g.1.map_rel_iff.mpr hac
    exact g.1.injective ((hUniqV₀ _ hgb).trans (hUniqV₀ _ hgc).symm)
  have hTwo : ∀ v : V, v = v₀ ∨ v = w₁ := fun v ↦ by
    obtain ⟨q⟩ := hconn.preconnected v₀ v
    have hwalk : ∀ {a b : V}, Γ.Walk a b →
        (a = v₀ ∨ a = w₁) → (b = v₀ ∨ b = w₁) := by
      intro a b r
      induction r with
      | nil => exact id
      | @cons _ y _ hxy _ ih =>
        intro hx; apply ih
        rcases hx with hx0 | hxw
        · exact Or.inr (hUniqV₀ y (hx0 ▸ hxy))
        · exact Or.inl (hUniqAll w₁ y v₀ (hxw ▸ hxy) hw₁.symm)
    exact hwalk q (Or.inl rfl)
  have hle2 : Nat.card V ≤ 2 := by
    let f : Bool → V := fun b ↦ if b then v₀ else w₁
    have hsurj : Function.Surjective f := fun v ↦ by
      rcases hTwo v with rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    exact (Nat.card_le_card_of_surjective f hsurj).trans
      (by rw [Nat.card_eq_fintype_card]; decide)
  omega

/-- If $M \le G$ acts regularly on $V$ and $\Gamma$ is connected, then the Cayley connection set
$\{x \in M \mid \Gamma.\mathrm{Adj}\;v_0\;(x \cdot v_0)\}$ generates $M$. -/
theorem closure_cayley_neighborSet_eq_top (hconn : Γ.Connected) {M : Subgroup G}
    (hReg : MulAction.IsRegular M V) (v₀ : V) :
    Subgroup.closure {x : M | Γ.Adj v₀ (x.1 • v₀)} = ⊤ := by
  let S : Set M := {x : M | Γ.Adj v₀ (x.1 • v₀)}
  rw [eq_top_iff]; intro m _
  obtain ⟨p⟩ := hconn.preconnected v₀ (m.1 • v₀)
  have hwalk : ∀ {a b : V}, Γ.Walk a b → ∀ (x y : M),
      x.1 • v₀ = a → y.1 • v₀ = b → x⁻¹ * y ∈ Subgroup.closure S := by
    intro a b q
    induction q with
    | nil =>
      intro x y hx hy
      have hxy : x = y := hReg.isSemiregular.smul_left_injective v₀ (hx.trans hy.symm)
      rw [hxy, inv_mul_cancel]; exact (Subgroup.closure S).one_mem
    | @cons u w _ huw _ ih =>
      intro x y hx hy
      obtain ⟨r, hr⟩ := hReg.isPretransitive.exists_smul_eq v₀ w
      have hstep : x⁻¹ * r ∈ S := by
        change Γ.Adj v₀ ((x⁻¹ * r).1 • v₀)
        have hadj := (x⁻¹).1.1.map_rel_iff.mpr huw
        have h1 : (x⁻¹).1.1 u = v₀ := by
          rw [← autSub_smul_eq, ← hx, Subgroup.coe_inv, inv_smul_smul]
        have h2 : (x⁻¹).1.1 w = (x⁻¹ * r).1 • v₀ := by
          rw [← autSub_smul_eq, ← hr, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul]; rfl
        rwa [h1, h2] at hadj
      have hrest : r⁻¹ * y ∈ Subgroup.closure S := ih r y hr hy
      have hprod : x⁻¹ * y = (x⁻¹ * r) * (r⁻¹ * y) := by group
      rw [hprod]
      exact (Subgroup.closure S).mul_mem (Subgroup.subset_closure hstep) hrest
  have h1 := hwalk p 1 m (one_smul G v₀) rfl
  simpa using h1

/-- If a subgroup $K \trianglelefteq X$ is isomorphic to $\mathrm{Fin}\,k \to T$ ($T$ nonabelian
simple) and $X$ acts transitively by conjugation on its coordinate subgroups, then $K$ is a
minimal normal subgroup of $X$. -/
private lemma isMinimalNormal_of_transitive_coordSubgroups {X T : Type*} [Group X] [Group T]
    [Group.IsNonabelianSimple T] {K : Subgroup X} [hKnorm : K.Normal] {k : ℕ} (hk : 1 ≤ k)
    (e : K ≃* (Fin k → T))
    (hConjTrans : ∀ i j : Fin k, ∃ x : X,
      (coordSubgroup e i).map (MulAut.conj x).toMonoidHom = coordSubgroup e j) :
    PaperLib.Subgroup.IsMinimalNormal K := by
  have hKne : K ≠ ⊥ := fun hbot ↦ by
    have hi0 : Fin k := ⟨0, by omega⟩
    have hne := coordSubgroup_ne_bot e hi0
    exact hne (le_bot_iff.mp ((coordSubgroup_le e hi0).trans hbot.le))
  refine ⟨hKnorm, hKne, fun L hLnorm hLK ↦ ?_⟩
  by_cases hLbot : L = ⊥
  · exact Or.inl hLbot
  · right
    refine le_antisymm hLK ?_
    have hex : ∃ (z : K) (i₀ : Fin k), z.1 ∈ L ∧ e z i₀ ≠ 1 := by
      obtain ⟨z, hzL, hz1⟩ : ∃ z ∈ L, z ≠ 1 := by
        by_contra hAll; push Not at hAll
        exact hLbot (eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (hAll x hx))
      have hzne : e ⟨z, hLK hzL⟩ ≠ 1 := fun h1 ↦
        hz1 (congrArg Subtype.val (e.injective (h1.trans (map_one e).symm)))
      have hex_i : ∃ i₀ : Fin k, e ⟨z, hLK hzL⟩ i₀ ≠ 1 := by
        by_contra hAll; push Not at hAll; exact hzne (funext hAll)
      obtain ⟨i₀, hi₀⟩ := hex_i
      exact ⟨⟨z, hLK hzL⟩, i₀, hzL, hi₀⟩
    obtain ⟨z, i₀, hzL, hzi₀⟩ := hex
    have hi₀ : coordSubgroup e i₀ ≤ L :=
      coordSubgroup_le_of_normal_in_N e (hLnorm.subgroupOf K) hzL hzi₀
    have hall : ∀ j : Fin k, coordSubgroup e j ≤ L := fun j ↦ by
      obtain ⟨x, hx⟩ := hConjTrans i₀ j
      rw [← hx]
      rintro _ ⟨y, hy, rfl⟩
      exact hLnorm.conj_mem y (hi₀ hy) x
    intro y hy
    let yK : K := ⟨y, hy⟩
    have hprod : ∀ S : Finset (Fin k),
        (e.symm (fun j ↦ if j ∈ S then e yK j else 1) : X) ∈ L := by
      classical
      intro S
      induction S using Finset.induction with
      | empty =>
        have h1 : (fun _ : Fin k ↦ (1 : T)) = 1 := rfl
        simp only [Finset.notMem_empty, ↓reduceIte, h1, map_one, OneMemClass.coe_one]
        exact L.one_mem
      | @insert a S ha ih =>
        have hsplit : (fun j : Fin k ↦ if j ∈ insert a S then e yK j else 1) =
            (fun j ↦ if j = a then e yK a else 1) *
              (fun j ↦ if j ∈ S then e yK j else 1) := by
          funext j; simp only [Pi.mul_apply, Finset.mem_insert]
          by_cases hja : j = a
          · subst hja; simp [ha]
          · simp [hja]
        rw [hsplit, map_mul, Subgroup.coe_mul]
        exact L.mul_mem (hall a ⟨e yK a, rfl⟩) ih
    have hfull := hprod Finset.univ
    have hfun : (fun j : Fin k ↦ if j ∈ (Finset.univ : Finset (Fin k)) then e yK j else 1) =
        e yK := funext fun j ↦ by simp
    rw [hfun, e.symm_apply_apply] at hfull
    exact hfull

end GraphHelpers

/-! ### 2. Elimination of holomorph compound ($\mathrm{HC}$) and compound diagonal ($\mathrm{CD}$)
-/

section CompoundCases

variable {V : Type*} [Finite V] {Γ : SimpleGraph V} {G : Subgroup (Γ ≃g Γ)}

/-- **Holomorph compound ($\mathrm{HC}$) elimination**: if $G \le (\Gamma \simeq_g \Gamma)$ acts
quasiprimitively on $V$ ($|V| \ge 3$, $\Gamma$ connected) with $2$-transitive local neighborhood
action at $v_0$, then $G$ cannot have two distinct minimal normal subgroups $M \neq N$ with
$M \simeq^* (\mathrm{Fin}\,m \to T)$ for $m \ge 2$ and $T$ finite nonabelian simple. -/
theorem not_two_minNormal_compound_of_twoArc (hconn : Γ.Connected) (hcard : 3 ≤ Nat.card V)
    [hQ : MulAction.IsQuasiPreprimitive G V] (v₀ : V)
    (φ : MulAction.stabilizer G v₀ →* Equiv.Perm (Γ.neighborSet v₀))
    (hφ : ∀ (g : MulAction.stabilizer G v₀) (w : Γ.neighborSet v₀),
      (φ g w : V) = g.1 • w.1)
    (h2loc : MulAction.IsMultiplyPretransitive φ.range (Γ.neighborSet v₀) 2)
    {M N : Subgroup G} (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (hne : M ≠ N)
    {m : ℕ} (hm : 2 ≤ m) {T : Type*} [Group T] [Finite T] [Group.IsNonabelianSimple T]
    (eM : M ≃* (Fin m → T)) : False := by
  have _ : Finite G := Finite.of_injective (fun g : G ↦ (g.1 : V ≃ V))
    fun _ _ h ↦ Subtype.ext (RelIso.ext fun v ↦ Equiv.congr_fun h v)
  have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have _ : MulAction.IsPretransitive G V := hQ.toIsPretransitive
  have _ : Nontrivial (Γ.neighborSet v₀) :=
    nontrivial_neighborSet_of_connected (G := G) hconn hcard v₀
  have hMnorm : M.Normal := hM.normal
  have hNnorm : N.Normal := hN.normal
  have hMreg : MulAction.IsRegular M V :=
    MulAction.isRegular_of_isMinimalNormal_of_ne (Ω := V) hM hN hne
  let ψ : M ≃* N := MulAction.minNormalMulEquiv hM hN hne v₀
  have hψ_smul : ∀ x : M, (ψ x : G) • v₀ = (x : G)⁻¹ • v₀ :=
    MulAction.minNormalMulEquiv_smul hM hN hne v₀
  have hcomm : ∀ (x : M) (y : N), (x : G) * (y : G) = (y : G) * (x : G) := fun x y ↦
    Subgroup.mem_centralizer_iff.mp (hM.le_centralizer_of_ne hN hne y.2) x.1 x.2
  let diag : M →* MulAction.stabilizer G v₀ :=
    { toFun := fun x ↦ ⟨x.1 * (ψ x).1, by
        change (x.1 * (ψ x).1) • v₀ = v₀
        rw [mul_smul, hψ_smul, smul_inv_smul]⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by
        change (a.1 * b.1) * (ψ (a * b)).1 = (a.1 * (ψ a).1) * (b.1 * (ψ b).1)
        rw [map_mul, Subgroup.coe_mul]
        calc (a.1 * b.1) * ((ψ a).1 * (ψ b).1)
            = a.1 * (b.1 * (ψ a).1) * (ψ b).1 := by group
          _ = a.1 * ((ψ a).1 * b.1) * (ψ b).1 := by rw [hcomm b (ψ a)]
          _ = (a.1 * (ψ a).1) * (b.1 * (ψ b).1) := by group) }
  have hdiag_smul : ∀ (x y : M),
      (diag x).1 • (y.1 • v₀) = (x * y * x⁻¹).1 • v₀ := fun x y ↦ by
    change (x.1 * (ψ x).1) • (y.1 • v₀) = (x.1 * y.1 * x.1⁻¹) • v₀
    rw [← mul_smul]
    have heq : (x.1 * (ψ x).1) * y.1 = (x.1 * y.1) * (ψ x).1 := by
      calc (x.1 * (ψ x).1) * y.1 = x.1 * ((ψ x).1 * y.1) := by group
        _ = x.1 * (y.1 * (ψ x).1) := by rw [← hcomm y (ψ x)]
        _ = (x.1 * y.1) * (ψ x).1 := by group
    rw [heq, mul_smul, hψ_smul, ← mul_smul]
  have hdiag_conj : ∀ (g : MulAction.stabilizer G v₀) (x : M),
      g * diag x * g⁻¹ = diag ⟨g.1 * x.1 * g.1⁻¹, hMnorm.conj_mem x.1 x.2 g.1⟩ := by
    intro g x
    let x' : M := ⟨g.1 * x.1 * g.1⁻¹, hMnorm.conj_mem x.1 x.2 g.1⟩
    let y' : N := ⟨g.1 * (ψ x).1 * g.1⁻¹, hNnorm.conj_mem (ψ x).1 (ψ x).2 g.1⟩
    have hy'eq : y' = ψ x' := by
      have hNreg : MulAction.IsRegular N V :=
        MulAction.isRegular_of_isMinimalNormal_of_ne (Ω := V) hN hM hne.symm
      apply hNreg.isSemiregular.smul_left_injective v₀
      change y'.1 • v₀ = (ψ x').1 • v₀
      rw [hψ_smul]
      have hgv₀ : g.1 • v₀ = v₀ := g.2
      have hginv : g.1⁻¹ • v₀ = v₀ := by rw [inv_smul_eq_iff]; exact hgv₀.symm
      calc y'.1 • v₀ = (g.1 * (ψ x).1 * g.1⁻¹) • v₀ := rfl
        _ = g.1 • ((ψ x).1 • (g.1⁻¹ • v₀)) := by rw [mul_smul, mul_smul]
        _ = g.1 • (x.1⁻¹ • v₀) := by rw [hginv, hψ_smul]
        _ = (g.1 * x.1⁻¹ * g.1⁻¹) • v₀ := by rw [mul_smul, mul_smul, hginv]
        _ = x'.1⁻¹ • v₀ := by
          have hxinv : x'.1⁻¹ = g.1 * x.1⁻¹ * g.1⁻¹ := by
            change (g.1 * x.1 * g.1⁻¹)⁻¹ = _; group
          rw [hxinv]
    apply Subtype.ext
    change g.1 * (x.1 * (ψ x).1) * g.1⁻¹ = x'.1 * (ψ x').1
    rw [← hy'eq]
    change g.1 * (x.1 * (ψ x).1) * g.1⁻¹ = (g.1 * x.1 * g.1⁻¹) * (g.1 * (ψ x).1 * g.1⁻¹)
    group
  let ρ : M →* φ.range := (φ.rangeRestrict).comp diag
  have hρ_inj : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hfixNbr : ∀ y : M, Γ.Adj v₀ (y.1 • v₀) → x * y * x⁻¹ = y := fun y hy ↦ by
      have h1 : φ (diag x) ⟨y.1 • v₀, hy⟩ = ⟨y.1 • v₀, hy⟩ := by
        have hEq : φ (diag x) = 1 := congrArg Subtype.val hx
        rw [hEq]; rfl
      have h2 : (diag x).1 • (y.1 • v₀) = y.1 • v₀ := by
        have := congrArg Subtype.val h1; rwa [hφ] at this
      rw [hdiag_smul] at h2
      exact hMreg.isSemiregular.smul_left_injective v₀ h2
    have hcentM : ∀ y : M, x * y * x⁻¹ = y := by
      have hcl := closure_cayley_neighborSet_eq_top hconn hMreg v₀
      intro y
      have hy : y ∈ Subgroup.closure {z : M | Γ.Adj v₀ (z.1 • v₀)} :=
        hcl ▸ Subgroup.mem_top y
      refine Subgroup.closure_induction (fun z hz ↦ hfixNbr z hz) (by group) ?_ ?_ hy
      · intro a b _ _ ha hb
        calc x * (a * b) * x⁻¹ = (x * a * x⁻¹) * (x * b * x⁻¹) := by group
          _ = a * b := by rw [ha, hb]
      · intro a _ ha
        calc x * a⁻¹ * x⁻¹ = (x * a * x⁻¹)⁻¹ := by group
          _ = a⁻¹ := by rw [ha]
    have hZ : x ∈ Subgroup.center M := Subgroup.mem_center_iff.mpr fun y ↦ by
      have h := hcentM y
      calc y * x = (x * y * x⁻¹) * x := by rw [h]
        _ = x * y := by group
    have hZbot : Subgroup.center M = ⊥ :=
      MulAction.center_eq_bot_of_isMinimalNormal_of_ne V hM hN hne
    rw [hZbot, Subgroup.mem_bot] at hZ
    exact hZ
  let K : Subgroup φ.range := ρ.range
  have hKnorm : K.Normal := ⟨fun _ hk g ↦ by
    obtain ⟨x, rfl⟩ := hk
    obtain ⟨g₀, hg₀⟩ := g.2
    refine ⟨⟨g₀.1 * x.1 * g₀.1⁻¹, hMnorm.conj_mem x.1 x.2 g₀.1⟩, Subtype.ext ?_⟩
    change φ (diag ⟨g₀.1 * x.1 * g₀.1⁻¹, _⟩) = g.1 * φ (diag x) * g.1⁻¹
    rw [← hdiag_conj g₀ x, map_mul, map_mul, map_inv, hg₀]⟩
  let eMK : M ≃* K := MulEquiv.ofBijective ρ.rangeRestrict
    ⟨fun a b h ↦ hρ_inj (congrArg Subtype.val h), ρ.rangeRestrict_surjective⟩
  let eK : K ≃* (Fin m → T) := eMK.symm.trans eM
  have heK_rho : ∀ x : M, eK ⟨ρ x, x, rfl⟩ = eM x := fun x ↦ by
    dsimp only [eK, MulEquiv.trans_apply]; congr 1
    exact eMK.symm_apply_apply x
  obtain ⟨act, hact, hMker, hTrans⟩ := exists_coordFactor_action_of_isMinimalNormal hM eM
  have hTransStab : MulAction.IsPretransitive
      (act.comp (MulAction.stabilizer G v₀).subtype).range (Fin m) := ⟨fun i j ↦ by
    obtain ⟨⟨_, ⟨g, rfl⟩⟩, hg⟩ := hTrans.exists_smul_eq i j
    obtain ⟨x, hx⟩ := hMreg.isPretransitive.exists_smul_eq (g • v₀) v₀
    have hxg : x.1 * g ∈ MulAction.stabilizer G v₀ := by
      change (x.1 * g) • v₀ = v₀; rw [mul_smul]; exact hx
    refine ⟨⟨act (x.1 * g), ⟨⟨x.1 * g, hxg⟩, rfl⟩⟩, ?_⟩
    have hx1 : act x.1 = 1 := MonoidHom.mem_ker.mp (hMker x.2)
    change act (x.1 * g) i = j
    have hg' : act g i = j := hg
    simpa only [map_mul, hx1, one_mul] using hg'⟩
  have hKmin : PaperLib.Subgroup.IsMinimalNormal K := by
    refine isMinimalNormal_of_transitive_coordSubgroups (by omega) eK fun i j ↦ ?_
    obtain ⟨⟨_, ⟨g₀, rfl⟩⟩, hg₀⟩ := hTransStab.exists_smul_eq i j
    let gφ : φ.range := ⟨φ g₀, g₀, rfl⟩
    refine ⟨gφ, ?_⟩
    ext ⟨σ, hσ⟩
    simp only [Subgroup.mem_map, mem_coordSubgroup_iff]
    constructor
    · rintro ⟨u, ⟨huK, hu0⟩, huEq⟩
      obtain ⟨x, hx⟩ := huK
      have hx_mem : x.1 ∈ coordSubgroup eM i := by
        rw [mem_coordSubgroup_iff]; refine ⟨x.2, fun r hr ↦ ?_⟩
        have h0 := hu0 r hr
        have hsub : (⟨u, ⟨x, hx⟩⟩ : K) = ⟨ρ x, x, rfl⟩ := Subtype.ext hx.symm
        rwa [hsub, heK_rho] at h0
      let x' : M := ⟨g₀.1 * x.1 * g₀.1⁻¹, hMnorm.conj_mem x.1 x.2 g₀.1⟩
      have hx'_mem : x'.1 ∈ coordSubgroup eM j := by
        have h1 : act g₀.1 i = j := hg₀
        rw [← h1, ← hact g₀.1 i]; exact ⟨x.1, hx_mem, rfl⟩
      have hconj_eq : gφ * u * gφ⁻¹ = ρ x' := by
        rw [← hx]; apply Subtype.ext
        change φ g₀ * φ (diag x) * (φ g₀)⁻¹ = φ (diag x')
        rw [← map_inv, ← map_mul, ← map_mul, hdiag_conj g₀ x]
      have hσ_eq : (⟨σ, hσ⟩ : φ.range) = ρ x' := huEq.symm.trans hconj_eq
      refine ⟨hσ_eq ▸ ⟨x', rfl⟩, fun r hr ↦ ?_⟩
      have hsub : (⟨⟨σ, hσ⟩, hσ_eq ▸ ⟨x', rfl⟩⟩ : K) = ⟨ρ x', x', rfl⟩ := Subtype.ext hσ_eq
      rw [hsub, heK_rho]
      exact ((mem_coordSubgroup_iff eM j).mp hx'_mem).2 r hr
    · rintro ⟨hKσ, hσ0⟩
      obtain ⟨x', hx'⟩ := hKσ
      have hx'_mem : x'.1 ∈ coordSubgroup eM j := by
        rw [mem_coordSubgroup_iff]; refine ⟨x'.2, fun r hr ↦ ?_⟩
        have h0 := hσ0 r hr
        have hsub : (⟨⟨σ, hσ⟩, ⟨x', hx'⟩⟩ : K) = ⟨ρ x', x', rfl⟩ := Subtype.ext hx'.symm
        rwa [hsub, heK_rho] at h0
      let x : M := ⟨g₀.1⁻¹ * x'.1 * g₀.1, by
        simpa using hMnorm.conj_mem x'.1 x'.2 g₀.1⁻¹⟩
      have hx_mem : x.1 ∈ coordSubgroup eM i := by
        have h1 : act g₀.1⁻¹ j = i := by
          rw [map_inv, Equiv.Perm.inv_eq_iff_eq]; exact hg₀.symm
        rw [← h1, ← hact g₀.1⁻¹ j]; exact ⟨x'.1, hx'_mem, rfl⟩
      refine ⟨ρ x, ⟨⟨x, rfl⟩, fun r hr ↦ ?_⟩, ?_⟩
      · rw [heK_rho]
        exact ((mem_coordSubgroup_iff eM i).mp hx_mem).2 r hr
      · apply Subtype.ext
        change φ g₀ * φ (diag x) * (φ g₀)⁻¹ = σ
        rw [← map_inv, ← map_mul, ← map_mul, hdiag_conj g₀ x]
        have hx'eq : (⟨g₀.1 * x.1 * g₀.1⁻¹,
            hMnorm.conj_mem x.1 x.2 g₀.1⟩ : M) = x' := by
          apply Subtype.ext
          change g₀.1 * (g₀.1⁻¹ * x'.1 * g₀.1) * g₀.1⁻¹ = x'.1; group
        rw [hx'eq]; exact congrArg Subtype.val hx'
  exact not_isMultiplyPretransitive_two_of_compound_minNormal h2loc hKmin hm eK

/-- **Compound diagonal ($\mathrm{CD}$) elimination**: if $N \simeq^* (\mathrm{Fin}\,\ell \to T)$
is minimal normal in $G$ and $H = e(N_{v_0}) \le (\mathrm{Fin}\,\ell \to T)$ is a subdirect
product with $k = |S| \ge 2$ diagonal classes, then the local neighborhood action cannot be
$2$-transitive. -/
theorem not_single_minNormal_diag_compound_of_twoArc (hconn : Γ.Connected)
    (hcard : 3 ≤ Nat.card V) [hQ : MulAction.IsQuasiPreprimitive G V] (v₀ : V)
    (φ : MulAction.stabilizer G v₀ →* Equiv.Perm (Γ.neighborSet v₀))
    (hφ : ∀ (g : MulAction.stabilizer G v₀) (w : Γ.neighborSet v₀),
      (φ g w : V) = g.1 • w.1)
    (h2loc : MulAction.IsMultiplyPretransitive φ.range (Γ.neighborSet v₀) 2)
    {N : Subgroup G} (hNmin : PaperLib.Subgroup.IsMinimalNormal N)
    {ℓ : ℕ} {T : Type*} [Group T] [Finite T] [Group.IsNonabelianSimple T]
    (e : N ≃* (Fin ℓ → T))
    {S : Finset (Fin ℓ)} (rep : Fin ℓ → S) (ψ : Fin ℓ → MulAut T)
    (hS : 2 ≤ S.card) (hrep_self : ∀ s : S, rep s.1 = s)
    (hψ : ∀ (i : Fin ℓ) (n : N), n.1 ∈ MulAction.stabilizer G v₀ →
      e n i = ψ i (e n (rep i).1))
    (hrep_iff : ∀ i j : Fin ℓ,
      DiagRel (((MulAction.stabilizer G v₀).subgroupOf N).map e.toMonoidHom) i j ↔
        rep i = rep j)
    (hbij : Function.Bijective (fun h : (((MulAction.stabilizer G v₀).subgroupOf N).map
      e.toMonoidHom) ↦ fun s : S ↦ h.1 s.1)) : False := by
  classical
  have _ : Finite G := Finite.of_injective (fun g : G ↦ (g.1 : V ≃ V))
    fun _ _ h ↦ Subtype.ext (RelIso.ext fun v ↦ Equiv.congr_fun h v)
  have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have _ : MulAction.IsPretransitive G V := hQ.toIsPretransitive
  have _ : Nontrivial (Γ.neighborSet v₀) :=
    nontrivial_neighborSet_of_connected (G := G) hconn hcard v₀
  have hNnorm : N.Normal := hNmin.normal
  have hNtrans : MulAction.IsPretransitive N V :=
    ((MulAction.isQuasiPreprimitive_iff_nontrivial_and_forall_normal_ne_bot G V).mp hQ).2
      N hNnorm hNmin.ne_bot
  let H : Subgroup (Fin ℓ → T) := ((MulAction.stabilizer G v₀).subgroupOf N).map e.toMonoidHom
  obtain ⟨act, hact, hNker, hTrans⟩ := exists_coordFactor_action_of_isMinimalNormal hNmin e
  have hTransStab : MulAction.IsPretransitive
      (act.comp (MulAction.stabilizer G v₀).subtype).range (Fin ℓ) := ⟨fun i j ↦ by
    obtain ⟨⟨_, ⟨g, rfl⟩⟩, hg⟩ := hTrans.exists_smul_eq i j
    obtain ⟨n, hn⟩ := hNtrans.exists_smul_eq (g • v₀) v₀
    have hng : n.1 * g ∈ MulAction.stabilizer G v₀ := by
      change (n.1 * g) • v₀ = v₀; rw [mul_smul]; exact hn
    refine ⟨⟨act (n.1 * g), ⟨⟨n.1 * g, hng⟩, rfl⟩⟩, ?_⟩
    have hn1 : act n.1 = 1 := MonoidHom.mem_ker.mp (hNker n.2)
    change act (n.1 * g) i = j
    have hg' : act g i = j := hg
    simpa only [map_mul, hn1, one_mul] using hg'⟩
  have hNotUniv : ∃ i₀ : Fin ℓ, i₀ ∉ S := by
    by_contra hAll; push Not at hAll
    have hNfix : ∀ n : N, n.1 • v₀ = v₀ := fun n ↦ by
      obtain ⟨⟨f, hf⟩, hfeq⟩ := hbij.2 (fun s : S ↦ e n s.1)
      have hfn : f = e n := funext fun i ↦ congrFun hfeq ⟨i, hAll i⟩
      obtain ⟨m, hm, hme⟩ := hf
      have hmn : m = n := e.injective (hme.trans hfn)
      exact hmn ▸ hm
    obtain ⟨v₁, hv₁⟩ := exists_ne v₀
    obtain ⟨n, hn⟩ := hNtrans.exists_smul_eq v₀ v₁
    exact hv₁ (hn.symm.trans (hNfix n))
  have hConjCoord : ∀ (g : MulAction.stabilizer G v₀) (i : Fin ℓ),
      ∃ α : MulAut T, ∀ n : N,
        e ⟨g.1 * n.1 * g.1⁻¹, hNnorm.conj_mem n.1 n.2 g.1⟩ (act g.1 i) = α (e n i) := by
    intro g i
    let f : T →* T :=
      { toFun := fun t ↦ e ⟨g.1 * coordHom e i t * g.1⁻¹,
          hNnorm.conj_mem _ (coordSubgroup_le e i ⟨t, rfl⟩) g.1⟩ (act g.1 i)
        map_one' := by
          have h1 : (⟨g.1 * coordHom e i 1 * g.1⁻¹,
              hNnorm.conj_mem _ (coordSubgroup_le e i ⟨1, rfl⟩) g.1⟩ : N) = 1 := by
            apply Subtype.ext; simp only [map_one, mul_one, mul_inv_cancel, OneMemClass.coe_one]
          rw [h1, map_one]; rfl
        map_mul' := fun a b ↦ by
          have hsub : (⟨g.1 * coordHom e i (a * b) * g.1⁻¹,
              hNnorm.conj_mem _ (coordSubgroup_le e i ⟨a * b, rfl⟩) g.1⟩ : N) =
              ⟨g.1 * coordHom e i a * g.1⁻¹,
                hNnorm.conj_mem _ (coordSubgroup_le e i ⟨a, rfl⟩) g.1⟩ *
              ⟨g.1 * coordHom e i b * g.1⁻¹,
                hNnorm.conj_mem _ (coordSubgroup_le e i ⟨b, rfl⟩) g.1⟩ := by
            apply Subtype.ext; change g.1 * coordHom e i (a * b) * g.1⁻¹ =
              (g.1 * coordHom e i a * g.1⁻¹) * (g.1 * coordHom e i b * g.1⁻¹)
            rw [map_mul]; group
          rw [hsub, map_mul, Pi.mul_apply] }
    have hf_inj : Function.Injective f := by
      rw [injective_iff_map_eq_one]; intro t ht
      have hmem : g.1 * coordHom e i t * g.1⁻¹ ∈ coordSubgroup e (act g.1 i) := by
        rw [← hact g.1 i]; exact ⟨coordHom e i t, ⟨t, rfl⟩, rfl⟩
      have hother : ∀ j ≠ act g.1 i,
          e ⟨g.1 * coordHom e i t * g.1⁻¹,
            hNnorm.conj_mem _ (coordSubgroup_le e i ⟨t, rfl⟩) g.1⟩ j = 1 :=
        ((mem_coordSubgroup_iff e (act g.1 i)).mp hmem).2
      have hall1 : e ⟨g.1 * coordHom e i t * g.1⁻¹,
          hNnorm.conj_mem _ (coordSubgroup_le e i ⟨t, rfl⟩) g.1⟩ = 1 := funext fun j ↦ by
        by_cases hj : j = act g.1 i
        · exact hj ▸ ht
        · exact hother j hj
      have h1 : g.1 * coordHom e i t * g.1⁻¹ = 1 :=
        congrArg Subtype.val (e.injective (hall1.trans (map_one e).symm))
      have ht1 : coordHom e i t = 1 := by
        calc coordHom e i t = g.1⁻¹ * (g.1 * coordHom e i t * g.1⁻¹) * g.1 := by group
          _ = 1 := by rw [h1]; group
      exact coordHom_injective e i (ht1.trans (map_one _).symm)
    let α : MulAut T :=
      MulEquiv.ofBijective f ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
    refine ⟨α, fun n ↦ ?_⟩
    let c : N := ⟨coordHom e i (e n i), coordSubgroup_le e i ⟨e n i, rfl⟩⟩
    let d : N := n * c⁻¹
    have hdi : e d i = 1 := by
      simp only [d, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply]
      have hci : e c i = e n i := eval_coordHom_self e i (e n i)
      rw [hci, mul_inv_cancel]
    have hd_conj : e ⟨g.1 * d.1 * g.1⁻¹, hNnorm.conj_mem d.1 d.2 g.1⟩ (act g.1 i) = 1 :=
      eval_conj_eq_one_of_eval_eq_one e (hact g.1 i) hdi
    have hsplit : (⟨g.1 * n.1 * g.1⁻¹, hNnorm.conj_mem n.1 n.2 g.1⟩ : N) =
        ⟨g.1 * d.1 * g.1⁻¹, hNnorm.conj_mem d.1 d.2 g.1⟩ *
          ⟨g.1 * c.1 * g.1⁻¹, hNnorm.conj_mem c.1 c.2 g.1⟩ := by
      apply Subtype.ext; change g.1 * n.1 * g.1⁻¹ = (g.1 * (n.1 * c.1⁻¹) * g.1⁻¹) *
        (g.1 * c.1 * g.1⁻¹); group
    rw [hsplit, map_mul, Pi.mul_apply, hd_conj, one_mul]; rfl
  have hConjDiag : ∀ (g : MulAction.stabilizer G v₀) (i j : Fin ℓ),
      DiagRel H i j → DiagRel H (act g.1 i) (act g.1 j) := by
    intro g i j hij
    rw [diagRel_iff] at hij ⊢
    obtain ⟨β, hβ⟩ := hij
    obtain ⟨αi, hαi⟩ := hConjCoord g i
    obtain ⟨αj, hαj⟩ := hConjCoord g j
    refine ⟨αi.symm.trans (β.trans αj), fun h hh ↦ ?_⟩
    obtain ⟨n, hn, rfl⟩ := hh
    let n₀ : N := ⟨g.1⁻¹ * n.1 * g.1, by simpa using hNnorm.conj_mem n.1 n.2 g.1⁻¹⟩
    have hn₀ : n₀.1 ∈ MulAction.stabilizer G v₀ := by
      change (g.1⁻¹ * n.1 * g.1) • v₀ = v₀
      have hgv : g.1 • v₀ = v₀ := g.2
      have hnv : n.1 • v₀ = v₀ := hn
      rw [mul_smul, mul_smul, hgv, hnv, inv_smul_eq_iff, hgv]
    have hneq : n = ⟨g.1 * n₀.1 * g.1⁻¹, hNnorm.conj_mem n₀.1 n₀.2 g.1⟩ := by
      apply Subtype.ext; change n.1 = g.1 * (g.1⁻¹ * n.1 * g.1) * g.1⁻¹; group
    have h1 := hαi n₀
    have h2 := hαj n₀
    rw [← hneq] at h1 h2
    have hrel := hβ (e n₀) ⟨n₀, hn₀, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply, h1, h2, αi.symm_apply_apply, hrel]
  have hOtherInClass : ∀ s : S, ∃ j : Fin ℓ, j ∉ S ∧ rep j = s := fun s ↦ by
    obtain ⟨i₀, hi₀⟩ := hNotUniv
    obtain ⟨⟨_, ⟨g, rfl⟩⟩, hg⟩ := hTransStab.exists_smul_eq (rep i₀).1 s.1
    have hdiag0 : DiagRel H (rep i₀).1 i₀ := (hrep_iff _ _).mpr (hrep_self (rep i₀))
    have hdiag1 : DiagRel H (act g.1 (rep i₀).1) (act g.1 i₀) := hConjDiag g _ _ hdiag0
    have hgs : act g.1 (rep i₀).1 = s.1 := hg
    rw [hgs] at hdiag1
    have hne_s : act g.1 i₀ ≠ s.1 := fun hEq ↦ by
      have : i₀ = (rep i₀).1 := (act g.1).injective (hEq.trans hgs.symm)
      exact hi₀ (this ▸ (rep i₀).2)
    have hrep_eq : rep (act g.1 i₀) = s := ((hrep_iff _ _).mp hdiag1).symm.trans (hrep_self s)
    refine ⟨act g.1 i₀, fun hmem ↦ hne_s ?_, hrep_eq⟩
    have := hrep_self ⟨act g.1 i₀, hmem⟩
    exact congrArg Subtype.val (this.symm.trans hrep_eq)
  let M : Subgroup G :=
    { carrier := {x : G | ∃ hx : x ∈ N, ∀ s : S, e ⟨x, hx⟩ s.1 = 1}
      one_mem' := ⟨N.one_mem, fun s ↦ by change e 1 s.1 = 1; rw [map_one]; rfl⟩
      mul_mem' := fun {a b} ⟨haN, ha⟩ ⟨hbN, hb⟩ ↦ ⟨N.mul_mem haN hbN, fun s ↦ by
        change e (⟨a, haN⟩ * ⟨b, hbN⟩) s.1 = 1
        rw [map_mul, Pi.mul_apply, ha s, hb s, mul_one]⟩
      inv_mem' := fun {a} ⟨haN, ha⟩ ↦ ⟨N.inv_mem haN, fun s ↦ by
        change e (⟨a, haN⟩⁻¹) s.1 = 1
        rw [map_inv, Pi.inv_apply, ha s, inv_one]⟩ }
  have hMleN : M ≤ N := fun _ h ↦ h.1
  have hMreg : MulAction.IsRegular M V := by
    refine ⟨⟨v₀⟩, ⟨fun v₁ v₂ ↦ ?_⟩, (MulAction.isSemiregular_iff_eq_one_of_smul_eq M V).mpr ?_⟩
    · obtain ⟨n₂, hn₂⟩ := hNtrans.exists_smul_eq v₀ v₂
      obtain ⟨n₁, hn₁⟩ := hNtrans.exists_smul_eq v₀ v₁
      obtain ⟨⟨_, hf₂⟩, hf₂eq⟩ := hbij.2 (fun s : S ↦ e n₂ s.1)
      obtain ⟨h₂, hh₂, rfl⟩ := hf₂
      obtain ⟨⟨_, hf₁⟩, hf₁eq⟩ := hbij.2 (fun s : S ↦ e n₁ s.1)
      obtain ⟨h₁, hh₁, rfl⟩ := hf₁
      let m₂ : M := ⟨(n₂ * h₂⁻¹).1, (n₂ * h₂⁻¹).2, fun s ↦ by
        change e (n₂ * h₂⁻¹) s.1 = 1
        have hs2 : e h₂ s.1 = e n₂ s.1 := congrFun hf₂eq s
        rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hs2, mul_inv_cancel]⟩
      let m₁ : M := ⟨(n₁ * h₁⁻¹).1, (n₁ * h₁⁻¹).2, fun s ↦ by
        change e (n₁ * h₁⁻¹) s.1 = 1
        have hs1 : e h₁ s.1 = e n₁ s.1 := congrFun hf₁eq s
        rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hs1, mul_inv_cancel]⟩
      refine ⟨m₂ * m₁⁻¹, ?_⟩
      have hm₂v : m₂.1 • v₀ = v₂ := by
        change (n₂.1 * h₂.1⁻¹) • v₀ = v₂
        have hh₂inv : h₂.1⁻¹ • v₀ = v₀ := by rw [inv_smul_eq_iff]; exact hh₂.symm
        rw [mul_smul, hh₂inv]; exact hn₂
      have hm₁v : m₁.1 • v₀ = v₁ := by
        change (n₁.1 * h₁.1⁻¹) • v₀ = v₁
        have hh₁inv : h₁.1⁻¹ • v₀ = v₀ := by rw [inv_smul_eq_iff]; exact hh₁.symm
        rw [mul_smul, hh₁inv]; exact hn₁
      change (m₂.1 * m₁.1⁻¹) • v₁ = v₂
      rw [mul_smul, ← hm₁v, inv_smul_smul, hm₂v]
    · intro m v hm
      obtain ⟨n, hn⟩ := hNtrans.exists_smul_eq v₀ v
      let m' : M := ⟨n.1⁻¹ * m.1 * n.1, by
        have hNmem : n.1⁻¹ * m.1 * n.1 ∈ N :=
          N.mul_mem (N.mul_mem (N.inv_mem n.2) (hMleN m.2)) n.2
        refine ⟨hNmem, fun s ↦ ?_⟩
        have h1 : (⟨n.1⁻¹ * m.1 * n.1, hNmem⟩ : N) = n⁻¹ * ⟨m.1, hMleN m.2⟩ * n :=
          Subtype.ext rfl
        rw [h1, map_mul, map_mul, map_inv, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply,
          m.2.2 s, mul_one, inv_mul_cancel]⟩
      have hm'v : m'.1 ∈ MulAction.stabilizer G v₀ := by
        have hn' : n.1 • v₀ = v := hn
        have hm' : m.1 • v = v := hm
        change (n.1⁻¹ * m.1 * n.1) • v₀ = v₀
        rw [mul_smul, mul_smul, hn', hm', inv_smul_eq_iff, hn']
      have hm'1 : e ⟨m'.1, hMleN m'.2⟩ = 1 := funext fun i ↦ by
        rw [hψ i ⟨m'.1, hMleN m'.2⟩ hm'v, m'.2.2 (rep i), map_one]; rfl
      have h1 : m'.1 = 1 :=
        congrArg (Subtype.val : N → G) (e.injective (hm'1.trans (map_one e).symm))
      apply Subtype.ext
      calc m.1 = n.1 * m'.1 * n.1⁻¹ := by
            change m.1 = n.1 * (n.1⁻¹ * m.1 * n.1) * n.1⁻¹; group
        _ = 1 := by rw [h1]; group
  let Nv : Subgroup G := N ⊓ MulAction.stabilizer G v₀
  let inclStab : Nv →* MulAction.stabilizer G v₀ := Subgroup.inclusion inf_le_right
  let ρ : Nv →* φ.range := (φ.rangeRestrict).comp inclStab
  have hρ_inj : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]; intro x hx
    have hfixNbr : ∀ y : M, Γ.Adj v₀ (y.1 • v₀) →
        x.1 * y.1 * x.1⁻¹ = y.1 := fun y hy ↦ by
      have h1 : φ (inclStab x) ⟨y.1 • v₀, hy⟩ = ⟨y.1 • v₀, hy⟩ := by
        have hEq : φ (inclStab x) = 1 := congrArg Subtype.val hx
        rw [hEq]; rfl
      have h2 : x.1 • (y.1 • v₀) = y.1 • v₀ := by
        have := congrArg Subtype.val h1; rwa [hφ] at this
      have hconjM : x.1 * y.1 * x.1⁻¹ ∈ M := by
        have hNmem : x.1 * y.1 * x.1⁻¹ ∈ N :=
          N.mul_mem (N.mul_mem x.2.1 (hMleN y.2)) (N.inv_mem x.2.1)
        refine ⟨hNmem, fun s ↦ ?_⟩
        have hsub : (⟨x.1 * y.1 * x.1⁻¹, hNmem⟩ : N) =
            ⟨x.1, x.2.1⟩ * ⟨y.1, hMleN y.2⟩ * ⟨x.1, x.2.1⟩⁻¹ := Subtype.ext rfl
        rw [hsub, map_mul, map_mul, map_inv, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply,
          y.2.2 s, mul_one, mul_inv_cancel]
      have h3 : (⟨x.1 * y.1 * x.1⁻¹, hconjM⟩ : M).1 • v₀ = y.1 • v₀ := by
        have hxinv : x.1⁻¹ • v₀ = v₀ := by rw [inv_smul_eq_iff]; exact x.2.2.symm
        change (x.1 * y.1 * x.1⁻¹) • v₀ = y.1 • v₀
        rw [mul_smul, mul_smul, hxinv]; exact h2
      exact congrArg Subtype.val (hMreg.isSemiregular.smul_left_injective v₀ h3)
    have hcentM : ∀ y : M, x.1 * y.1 * x.1⁻¹ = y.1 := by
      have hcl := closure_cayley_neighborSet_eq_top hconn hMreg v₀
      intro y
      have hy : y ∈ Subgroup.closure {z : M | Γ.Adj v₀ (z.1 • v₀)} :=
        hcl ▸ Subgroup.mem_top y
      refine Subgroup.closure_induction (fun z hz ↦ hfixNbr z hz)
        (by rw [OneMemClass.coe_one]; group) ?_ ?_ hy
      · intro a b _ _ ha hb
        calc x.1 * (a.1 * b.1) * x.1⁻¹
            = (x.1 * a.1 * x.1⁻¹) * (x.1 * b.1 * x.1⁻¹) := by group
          _ = a.1 * b.1 := by rw [ha, hb]
      · intro a _ ha
        calc x.1 * a.1⁻¹ * x.1⁻¹ = (x.1 * a.1 * x.1⁻¹)⁻¹ := by group
          _ = a.1⁻¹ := by rw [ha]
    have hx_all : ∀ s : S, e ⟨x.1, x.2.1⟩ s.1 = 1 := fun s ↦ by
      obtain ⟨j, hjNotS, hjrep⟩ := hOtherInClass s
      have hcommT : ∀ t : T, e ⟨x.1, x.2.1⟩ j * t = t * e ⟨x.1, x.2.1⟩ j := fun t ↦ by
        let yt : M := ⟨coordHom e j t, coordSubgroup_le e j ⟨t, rfl⟩, fun s' ↦ by
          have hne' : s'.1 ≠ j := fun hEq ↦ hjNotS (hEq ▸ s'.2)
          exact eval_coordHom_ne e hne' t⟩
        have hEq := hcentM yt
        have hNeq : (⟨x.1, x.2.1⟩ : N) * ⟨yt.1, hMleN yt.2⟩ =
            ⟨yt.1, hMleN yt.2⟩ * ⟨x.1, x.2.1⟩ := by
          apply Subtype.ext; change x.1 * yt.1 = yt.1 * x.1
          calc x.1 * yt.1 = (x.1 * yt.1 * x.1⁻¹) * x.1 := by group
            _ = yt.1 * x.1 := by rw [hEq]
        have hEv := congrFun (congrArg e hNeq) j
        simp only [map_mul, Pi.mul_apply] at hEv
        have hytj : e ⟨yt.1, hMleN yt.2⟩ j = t := eval_coordHom_self e j t
        rwa [hytj] at hEv
      have hxj1 : e ⟨x.1, x.2.1⟩ j = 1 := by
        have hZ : e ⟨x.1, x.2.1⟩ j ∈ Subgroup.center T :=
          Subgroup.mem_center_iff.mpr fun t ↦ (hcommT t).symm
        rwa [Group.IsNonabelianSimple.center_eq_bot, Subgroup.mem_bot] at hZ
      have hrel := hψ j ⟨x.1, x.2.1⟩ x.2.2
      rw [hxj1, hjrep] at hrel
      exact (ψ j).injective (hrel.symm.trans (map_one _).symm)
    have hx1 : e ⟨x.1, x.2.1⟩ = 1 := funext fun i ↦ by
      rw [hψ i ⟨x.1, x.2.1⟩ x.2.2, hx_all (rep i), map_one]; rfl
    exact Subtype.ext (congrArg (Subtype.val : N → G) (e.injective (hx1.trans (map_one e).symm)))
  let K : Subgroup φ.range := ρ.range
  have hKnorm : K.Normal := ⟨fun _ hk g ↦ by
    obtain ⟨x, rfl⟩ := hk
    obtain ⟨g₀, hg₀⟩ := g.2
    have hconj_mem : g₀.1 * x.1 * g₀.1⁻¹ ∈ Nv :=
      ⟨hNnorm.conj_mem x.1 x.2.1 g₀.1, by
        have hg0 : g₀.1 • v₀ = v₀ := g₀.2
        have hg0inv : g₀.1⁻¹ • v₀ = v₀ := by rw [inv_smul_eq_iff]; exact hg0.symm
        change (g₀.1 * x.1 * g₀.1⁻¹) • v₀ = v₀
        rw [mul_smul, mul_smul, hg0inv, x.2.2, hg0]⟩
    let x' : Nv := ⟨g₀.1 * x.1 * g₀.1⁻¹, hconj_mem⟩
    refine ⟨x', Subtype.ext ?_⟩
    change φ (inclStab x') = g.1 * φ (inclStab x) * g.1⁻¹
    have hsub : inclStab x' = g₀ * inclStab x * g₀⁻¹ := Subtype.ext rfl
    rw [hsub, map_mul, map_mul, map_inv, hg₀]⟩
  let eNvH : Nv ≃* H :=
    { toFun := fun x ↦ ⟨e ⟨x.1, x.2.1⟩, ⟨x.1, x.2.1⟩, x.2.2, rfl⟩
      invFun := fun h ↦ ⟨(e.symm h.1).1, (e.symm h.1).2, by
        obtain ⟨n, hn, hne⟩ := h.2
        have hEq : e.symm h.1 = n := e.injective ((e.apply_symm_apply h.1).trans hne.symm)
        exact hEq ▸ hn⟩
      left_inv := fun x ↦ Subtype.ext
        (congrArg (Subtype.val : N → G) (e.symm_apply_apply ⟨x.1, x.2.1⟩))
      right_inv := fun h ↦ Subtype.ext (e.apply_symm_apply h.1)
      map_mul' := fun a b ↦ Subtype.ext (map_mul e ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩) }
  let eHS : H ≃* (S → T) :=
    MulEquiv.ofBijective
      (show H →* (S → T) from
        { toFun := fun h s ↦ h.1 s.1
          map_one' := funext fun _ ↦ rfl
          map_mul' := fun _ _ ↦ funext fun _ ↦ rfl })
      hbij
  let eFinS : Fin S.card ≃ S := (Finset.equivFin S).symm
  let eST : (S → T) ≃* (Fin S.card → T) :=
    { toFun := fun f r ↦ f (eFinS r)
      invFun := fun f s ↦ f (eFinS.symm s)
      left_inv := fun f ↦ funext fun s ↦ by simp
      right_inv := fun f ↦ funext fun r ↦ by simp
      map_mul' := fun _ _ ↦ funext fun _ ↦ rfl }
  let eNvK : Nv ≃* K := MulEquiv.ofBijective ρ.rangeRestrict
    ⟨fun a b h ↦ hρ_inj (congrArg Subtype.val h), ρ.rangeRestrict_surjective⟩
  let eK : K ≃* (Fin S.card → T) := (eNvK.symm.trans eNvH).trans (eHS.trans eST)
  have heK_eval : ∀ (x : Nv) (r : Fin S.card),
      eK ⟨ρ x, x, rfl⟩ r = e ⟨x.1, x.2.1⟩ (eFinS r).1 := fun x r ↦ by
    dsimp only [eK, MulEquiv.trans_apply]
    have h1 : eNvK.symm ⟨ρ x, x, rfl⟩ = x := eNvK.symm_apply_apply x
    rw [h1]; rfl
  have hKmin : PaperLib.Subgroup.IsMinimalNormal K := by
    refine isMinimalNormal_of_transitive_coordSubgroups (by omega) eK fun r₁ r₂ ↦ ?_
    obtain ⟨⟨_, ⟨g₀, rfl⟩⟩, hg₀⟩ :=
      hTransStab.exists_smul_eq (eFinS r₁).1 (eFinS r₂).1
    let gφ : φ.range := ⟨φ g₀, g₀, rfl⟩
    refine ⟨gφ, ?_⟩
    have hdiag_neq : ∀ r' : Fin S.card, r' ≠ r₂ →
        rep (act g₀.1⁻¹ (eFinS r').1) ≠ eFinS r₁ := fun r' hr' hEq ↦ by
      have h1 : DiagRel H (eFinS r₁).1 (act g₀.1⁻¹ (eFinS r').1) :=
        (hrep_iff _ _).mpr ((hrep_self _).trans hEq.symm)
      have h2 := hConjDiag g₀ _ _ h1
      have h3 : act g₀.1 (eFinS r₁).1 = (eFinS r₂).1 := hg₀
      have h4 : act g₀.1 (act g₀.1⁻¹ (eFinS r').1) = (eFinS r').1 := by
        rw [map_inv]; exact (act g₀.1).apply_symm_apply _
      rw [h3, h4] at h2
      have h5 : eFinS r₂ = eFinS r' :=
        (hrep_self _).symm.trans (((hrep_iff _ _).mp h2).trans (hrep_self _))
      exact hr' (eFinS.injective h5.symm)
    ext ⟨σ, hσ⟩
    simp only [Subgroup.mem_map, mem_coordSubgroup_iff]
    constructor
    · rintro ⟨u, ⟨huK, hu0⟩, huEq⟩
      obtain ⟨x, hx⟩ := huK
      have hconj_mem : g₀.1 * x.1 * g₀.1⁻¹ ∈ Nv :=
        ⟨hNnorm.conj_mem x.1 x.2.1 g₀.1, by
          have hg0 : g₀.1 • v₀ = v₀ := g₀.2
          have hg0inv : g₀.1⁻¹ • v₀ = v₀ := by rw [inv_smul_eq_iff]; exact hg0.symm
          change (g₀.1 * x.1 * g₀.1⁻¹) • v₀ = v₀
          rw [mul_smul, mul_smul, hg0inv, x.2.2, hg0]⟩
      let x' : Nv := ⟨g₀.1 * x.1 * g₀.1⁻¹, hconj_mem⟩
      have hconj_eq : gφ * u * gφ⁻¹ = ρ x' := by
        rw [← hx]; apply Subtype.ext
        change φ g₀ * φ (inclStab x) * (φ g₀)⁻¹ = φ (inclStab x')
        have hsub : inclStab x' = g₀ * inclStab x * g₀⁻¹ := Subtype.ext rfl
        rw [hsub, map_mul, map_mul, map_inv]
      have hσ_eq : (⟨σ, hσ⟩ : φ.range) = ρ x' := huEq.symm.trans hconj_eq
      refine ⟨hσ_eq ▸ ⟨x', rfl⟩, fun r' hr' ↦ ?_⟩
      have hsubK : (⟨⟨σ, hσ⟩, hσ_eq ▸ ⟨x', rfl⟩⟩ : K) = ⟨ρ x', x', rfl⟩ := Subtype.ext hσ_eq
      rw [hsubK, heK_eval]
      obtain ⟨α', hα'⟩ := hConjCoord g₀ (act g₀.1⁻¹ (eFinS r').1)
      have hact_inv : act g₀.1 (act g₀.1⁻¹ (eFinS r').1) = (eFinS r').1 := by
        rw [map_inv]; exact (act g₀.1).apply_symm_apply _
      have hval := hα' ⟨x.1, x.2.1⟩
      rw [hact_inv] at hval
      change e ⟨g₀.1 * x.1 * g₀.1⁻¹, hNnorm.conj_mem x.1 x.2.1 g₀.1⟩ (eFinS r').1 = 1
      rw [hval, hψ _ ⟨x.1, x.2.1⟩ x.2.2]
      let r0 : Fin S.card := eFinS.symm (rep (act g₀.1⁻¹ (eFinS r').1))
      have hr0_ne : r0 ≠ r₁ := fun hEq ↦ hdiag_neq r' hr' <| by
        have := congrArg eFinS hEq; simpa [r0] using this
      have h0 := hu0 r0 hr0_ne
      have hsubU : (⟨u, ⟨x, hx⟩⟩ : K) = ⟨ρ x, x, rfl⟩ := Subtype.ext hx.symm
      rw [hsubU, heK_eval] at h0
      have hrep_eq : (eFinS r0).1 = (rep (act g₀.1⁻¹ (eFinS r').1)).1 := by simp [r0]
      rw [← hrep_eq, h0, map_one, map_one]
    · rintro ⟨hKσ, hσ0⟩
      obtain ⟨x', hx'⟩ := hKσ
      have hconj_mem : g₀.1⁻¹ * x'.1 * g₀.1 ∈ Nv :=
        ⟨by simpa using hNnorm.conj_mem x'.1 x'.2.1 g₀.1⁻¹, by
          have hg0 : g₀.1 • v₀ = v₀ := g₀.2
          have hg0inv : g₀.1⁻¹ • v₀ = v₀ := by rw [inv_smul_eq_iff]; exact hg0.symm
          change (g₀.1⁻¹ * x'.1 * g₀.1) • v₀ = v₀
          rw [mul_smul, mul_smul, hg0, x'.2.2, hg0inv]⟩
      let x : Nv := ⟨g₀.1⁻¹ * x'.1 * g₀.1, hconj_mem⟩
      refine ⟨ρ x, ⟨⟨x, rfl⟩, fun r' hr' ↦ ?_⟩, ?_⟩
      · rw [heK_eval]
        obtain ⟨α', hα'⟩ := hConjCoord g₀⁻¹ (act g₀.1 (eFinS r').1)
        have hact_inv : act (g₀⁻¹).1 (act g₀.1 (eFinS r').1) = (eFinS r').1 := by
          rw [Subgroup.coe_inv, map_inv]; exact (act g₀.1).symm_apply_apply _
        have hval := hα' ⟨x'.1, x'.2.1⟩
        rw [hact_inv] at hval
        change e ⟨g₀.1⁻¹ * x'.1 * g₀.1, _⟩ (eFinS r').1 = 1
        have hsubN : (⟨g₀.1⁻¹ * x'.1 * g₀.1, x.2.1⟩ : N) =
            ⟨(g₀⁻¹).1 * x'.1 * (g₀⁻¹).1⁻¹,
              hNnorm.conj_mem x'.1 x'.2.1 (g₀⁻¹).1⟩ := by
          apply Subtype.ext
          change g₀.1⁻¹ * x'.1 * g₀.1 = g₀.1⁻¹ * x'.1 * (g₀.1⁻¹)⁻¹; group
        rw [hsubN, hval, hψ _ ⟨x'.1, x'.2.1⟩ x'.2.2]
        let r0 : Fin S.card := eFinS.symm (rep (act g₀.1 (eFinS r').1))
        have hr0_ne : r0 ≠ r₂ := fun hEq ↦ hr' <| by
          have hrep2 : rep (act g₀.1 (eFinS r').1) = eFinS r₂ := by
            have := congrArg eFinS hEq; simpa [r0] using this
          have h1 : DiagRel H (eFinS r₂).1 (act g₀.1 (eFinS r').1) :=
            (hrep_iff _ _).mpr ((hrep_self _).trans hrep2.symm)
          have h2 := hConjDiag g₀⁻¹ _ _ h1
          have h3 : act (g₀⁻¹).1 (eFinS r₂).1 = (eFinS r₁).1 := by
            rw [Subgroup.coe_inv, map_inv, Equiv.Perm.inv_eq_iff_eq]; exact hg₀.symm
          rw [h3, hact_inv] at h2
          have h5 : eFinS r₁ = eFinS r' :=
            (hrep_self _).symm.trans (((hrep_iff _ _).mp h2).trans (hrep_self _))
          exact eFinS.injective h5.symm
        have h0 := hσ0 r0 hr0_ne
        have hsubK : (⟨⟨σ, hσ⟩, ⟨x', hx'⟩⟩ : K) = ⟨ρ x', x', rfl⟩ :=
          Subtype.ext hx'.symm
        rw [hsubK, heK_eval] at h0
        have hrep_eq : (eFinS r0).1 = (rep (act g₀.1 (eFinS r').1)).1 := by simp [r0]
        rw [← hrep_eq, h0, map_one, map_one]
      · apply Subtype.ext
        change φ g₀ * φ (inclStab x) * (φ g₀)⁻¹ = σ
        have hsub : g₀ * inclStab x * g₀⁻¹ = inclStab x' := by
          apply Subtype.ext
          change g₀.1 * (g₀.1⁻¹ * x'.1 * g₀.1) * g₀.1⁻¹ = x'.1; group
        rw [← map_inv, ← map_mul, ← map_mul, hsub]
        exact congrArg Subtype.val hx'
  exact not_isMultiplyPretransitive_two_of_compound_minNormal h2loc hKmin hS eK

end CompoundCases

end PaperLib.PraegerSocle
