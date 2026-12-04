/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.FiniteSimpleGroup.PraegerSimpleDiagonal
public import PaperLib.GroupTheory.FiniteSimpleGroup.PraegerProductAction

import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle

/-!
# Praeger's Quasiprimitive $2$-Arc-Transitive Classification Dispatch

This module combines the O'Nan–Scott socle dichotomy (`MulAction.quasiprimitive_socle_dichotomy`)
with the affine, twisted-wreath, and product-action realizations (`PraegerSocleAction`,
`PraegerProductAction`), the compound-case exclusions $\mathrm{HC}/\mathrm{CD}$
(`PraegerCompoundDiagonal`), and the diagonal isolated-involution reductions
$\mathrm{HS}/\mathrm{SD}$ (`PraegerSimpleDiagonal`) to prove the full four-type classification
($\mathrm{HA}$, $\mathrm{AS}$, $\mathrm{TW}$, $\mathrm{PA}$) for finite connected quasiprimitive
$(G, 2)$-arc-transitive simple graphs modulo the non-existence of isolated involutions in finite
nonabelian simple groups (Glauberman's $Z^*$-Theorem).

## Main declarations

- `PraegerSocle.praeger_four_way_of_no_isolatedInvolution`: complete O'Nan–Scott dispatch yielding
  one of the four Praeger types ($\mathrm{HA}$, $\mathrm{AS}$, $\mathrm{TW}$, $\mathrm{PA}$) given
  the $Z^*$-consequence `∀ T, IsNonabelianSimple T → ¬ HasIsolatedInvolution T`.
-/

public section

namespace PraegerSocle

export PaperLib.PraegerSocle (HasIsolatedInvolution)

private lemma isNonabelianSimple_of_finPi_minNormal {G : Type*} [Group G]
    {M T : Subgroup G} {ℓ : ℕ} (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hCenter : Subgroup.center (Subgroup.socle G) = ⊥)
    (hTsimp : IsSimpleGroup T) (eM : M ≃* (Fin ℓ → T)) :
    Group.IsNonabelianSimple T := by
  have _ : IsSimpleGroup T := hTsimp
  refine ⟨fun hComm ↦ ?_⟩
  have hMcomm : IsMulCommutative M :=
    .of_comm fun a b ↦ eM.injective (funext fun i ↦ by
      simp only [map_mul, Pi.mul_apply]; exact hComm.is_comm.comm _ _)
  have hSocLe : Subgroup.socle G ≤ Subgroup.centralizer (M : Set G) :=
    Subgroup.socle_le_iff.mpr fun K hK ↦ by
      by_cases hKM : K = M
      · subst hKM
        intro x hx y hy
        exact congrArg Subtype.val (hMcomm.is_comm.comm ⟨y, hy⟩ ⟨x, hx⟩)
      · exact hM.le_centralizer_of_ne hK (Ne.symm hKM)
  have hMle : M ≤ Subgroup.socle G := Subgroup.le_socle_of_isMinimalNormal hM
  have hMbot : M = ⊥ := eq_bot_iff.mpr fun m hm ↦ by
    have hmem : (⟨m, hMle hm⟩ : Subgroup.socle G) ∈ Subgroup.center (Subgroup.socle G) :=
      Subgroup.mem_center_iff.mpr fun s ↦ Subtype.ext <|
        (Subgroup.mem_centralizer_iff.mp (hSocLe s.2) m hm).symm
    rw [hCenter, Subgroup.mem_bot] at hmem
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val hmem)
  exact hM.ne_bot hMbot

private def finOnePiEquiv (T : Type*) [Group T] : (Fin 1 → T) ≃* T where
  toFun f := f 0
  invFun t _ := t
  left_inv f := funext fun i ↦ by rw [Subsingleton.elim i 0]
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma isNonabelianSimple_of_mulEquiv {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) [hB : Group.IsNonabelianSimple B] : Group.IsNonabelianSimple A :=
  @Group.IsNonabelianSimple.mk A _ e.isSimpleGroup fun hComm ↦ hB.not_isMulCommutative <|
    .of_comm fun x y ↦ e.symm.injective (by rw [map_mul, map_mul, hComm.is_comm.comm])

/-- **O'Nan–Scott Four-Type Dispatch for Quasiprimitive $2$-Arc-Transitive Graphs**: given the
$Z^*$-Theorem consequence that no finite nonabelian simple group admits an isolated involution,
every finite connected $(G, 2)$-arc-transitive simple graph on $|V| \ge 3$ vertices with
$G \le (\Gamma \simeq_g \Gamma)$ acting quasiprimitively on $V$ belongs to one of the four Praeger
types $\mathrm{HA}$, $\mathrm{AS}$, $\mathrm{TW}$, or $\mathrm{PA}$. -/
theorem praeger_four_way_of_no_isolatedInvolution.{u} {V : Type u} [Finite V] {Γ : SimpleGraph V}
    {G : Subgroup (Γ ≃g Γ)} (hconn : Γ.Connected) (hcard : 3 ≤ Nat.card V)
    [hQ : MulAction.IsQuasiPreprimitive G V] (v₀ : V)
    (φ : MulAction.stabilizer G v₀ →* Equiv.Perm (Γ.neighborSet v₀))
    (hφ : ∀ (g : MulAction.stabilizer G v₀) (w : Γ.neighborSet v₀),
      (φ g w : V) = g.1 • w.1)
    (h2loc : MulAction.IsMultiplyPretransitive φ.range (Γ.neighborSet v₀) 2)
    (hZStar : ∀ (T : Type u) [Group T] [Finite T] [Group.IsNonabelianSimple T],
      ¬ HasIsolatedInvolution T) :
    MulAction.IsHolomorphAffine G V ∨
    (Nontrivial V ∧ FaithfulSMul G V ∧ MulAction.IsQuasiPreprimitive G V ∧
      Group.IsAlmostSimple G) ∨
    (Nontrivial V ∧ FaithfulSMul G V ∧ MulAction.IsQuasiPreprimitive G V ∧
      PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) ∧
      (∀ M : Subgroup G, PaperLib.Subgroup.IsMinimalNormal M → M = Subgroup.socle G) ∧
      MulAction.IsRegular (Subgroup.socle G) V ∧
      ∃ (ℓ : ℕ) (T : Subgroup G) (e : Subgroup.socle G ≃* (Fin ℓ → T))
        (act : G →* Equiv.Perm (Fin ℓ)),
        2 ≤ ℓ ∧ Group.IsNonabelianSimple T ∧ Nat.card V = Nat.card T ^ ℓ ∧
        MulAction.IsPretransitive act.range (Fin ℓ) ∧
        (∀ (g : G) (i : Fin ℓ),
          (coordSubgroup e i).map (MulAut.conj g).toMonoidHom =
            coordSubgroup e (act g i)) ∧
        ∃ (P : Subgroup G) (Q : Subgroup P) (i₀ : Fin ℓ) (ψ : Q →* MulAut T),
          MulAction.IsPretransitive (act.comp P.subtype).range (Fin ℓ) ∧
          (∀ p : P, p ∈ Q ↔ act p.1 i₀ = i₀) ∧
          MulAction.IsPermActionEquiv G V (TwistedWreathProduct ψ) (twistedWreathBase ψ)) ∨
    (Nontrivial V ∧ FaithfulSMul G V ∧ MulAction.IsQuasiPreprimitive G V ∧
      PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) ∧
      (∀ M : Subgroup G, PaperLib.Subgroup.IsMinimalNormal M → M = Subgroup.socle G) ∧
      ¬ MulAction.IsRegular (Subgroup.socle G) V ∧
      ∃ (ℓ d : ℕ) (T : Subgroup G) (e : Subgroup.socle G ≃* (Fin ℓ → T))
        (act : G →* Equiv.Perm (Fin ℓ)) (H : Subgroup (Equiv.Perm (Fin d)))
        (G' : Subgroup (TauCeti.WreathProduct H (Fin ℓ))),
        2 ≤ ℓ ∧ 5 ≤ d ∧ Group.IsNonabelianSimple T ∧
        MulAction.IsPretransitive act.range (Fin ℓ) ∧
        (∀ (g : G) (i : Fin ℓ),
          (coordSubgroup e i).map (MulAut.conj g).toMonoidHom =
            coordSubgroup e (act g i)) ∧
        MulAction.IsPreprimitive H (Fin d) ∧ MulAction.IsAlmostSimplePrimitive H (Fin d) ∧
        Nonempty (Subgroup.socle H ≃* T) ∧
        ∃ (eG : G ≃* G') (pV : V → (Fin ℓ → Fin d)),
          Function.Surjective pV ∧ (∀ (g : G) (v : V), pV (g • v) = eG g • pV v) ∧
          ∀ g : G, g ∈ Subgroup.socle G ↔
            (eG g).1.right = 1 ∧ ∀ i : Fin ℓ, (eG g).1.left i ∈ Subgroup.socle H) := by
  classical
  have _ : Finite G := Finite.of_injective (fun g : G ↦ (g.1 : V ≃ V))
    fun _ _ h ↦ Subtype.ext (RelIso.ext fun v ↦ Equiv.congr_fun h v)
  have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have _ : FaithfulSMul G V := ⟨fun h ↦ Subtype.ext (RelIso.ext h)⟩
  rcases MulAction.quasiprimitive_socle_dichotomy (G := G) (Ω := V) with
    ⟨⟨hSocMin, _, hSocReg, p, d, hp, hd, ⟨eSoc⟩, _, hVcard⟩, _⟩ |
    ⟨⟨_, _, hCenter, _, hCent⟩, _⟩
  · exact Or.inl (isHolomorphAffine_of_comm_socle hSocMin hSocReg hp hd eSoc hVcard)
  · have _ : MulAction.IsPretransitive G V := hQ.toIsPretransitive
    have _ : Nontrivial G := by
      obtain ⟨v₁, hv₁⟩ := exists_ne v₀
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G v₀ v₁
      exact ⟨⟨g, 1, fun h ↦ hv₁ (by rw [← hg, h, one_smul])⟩⟩
    obtain ⟨M, hM, _⟩ :=
      Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot (G := G) (K := ⊤) top_ne_bot
    obtain ⟨ℓ, T, hℓpos, hTsimp, ⟨eM⟩⟩ := Subgroup.exists_isSimpleGroup_finPi_of_isMinimalNormal hM
    have hTnonab : Group.IsNonabelianSimple T :=
      isNonabelianSimple_of_finPi_minNormal hM hCenter hTsimp eM
    by_cases hAll : ∀ N : Subgroup G, PaperLib.Subgroup.IsMinimalNormal N → N = M
    · have hSoc : Subgroup.socle G = M := le_antisymm
        (Subgroup.socle_le_iff.mpr fun N hN ↦ (hAll N hN).le)
        (Subgroup.le_socle_of_isMinimalNormal hM)
      have hSocMin : PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) := hSoc ▸ hM
      have hSocUniq : ∀ N : Subgroup G,
          PaperLib.Subgroup.IsMinimalNormal N → N = Subgroup.socle G :=
        fun N hN ↦ (hAll N hN).trans hSoc.symm
      by_cases hℓ1 : ℓ = 1
      · subst hℓ1
        have _ : Group.IsNonabelianSimple M :=
          isNonabelianSimple_of_mulEquiv (eM.trans (finOnePiEquiv T))
        exact Or.inr (Or.inl ⟨inferInstance, inferInstance, hQ,
          MulAction.isAlmostSimple_of_isQuasiPreprimitive_of_unique_isMinimalNormal V hM hAll⟩)
      · have hℓ2 : 2 ≤ ℓ := by omega
        let e : Subgroup.socle G ≃* (Fin ℓ → T) := (MulEquiv.subgroupCongr hSoc).trans eM
        obtain ⟨act, hact, hNker, hTrans⟩ := exists_coordFactor_action_of_isMinimalNormal hSocMin e
        by_cases hReg : MulAction.IsRegular (Subgroup.socle G) V
        · obtain ⟨P, Q, i₀, ψ, hTransP, hQiff, hPerm⟩ :=
            exists_twistedWreath_of_regular_socle hℓ2 hReg e act hact hNker hTrans
          have hcardV : Nat.card V = Nat.card T ^ ℓ := by
            rw [← hReg.natCard_eq, Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin]
          exact Or.inr (Or.inr (Or.inl ⟨inferInstance, inferInstance, hQ, hSocMin, hSocUniq, hReg,
            ℓ, T, e, act, hℓ2, hTnonab, hcardV, hTrans, hact, P, Q, i₀, ψ, hTransP, hQiff, hPerm⟩))
        · by_cases hProp : ∃ i₀ : Fin ℓ,
              ((Pi.evalMonoidHom (fun _ : Fin ℓ ↦ T) i₀).comp
                (e.toMonoidHom.comp
                  ((MulAction.stabilizer G v₀).subgroupOf (Subgroup.socle G)).subtype)).range ≠ ⊤
          · obtain ⟨i₀, hi₀⟩ := hProp
            obtain ⟨d, H, G', hd, hPrimH, hASH, hSocH, eG, pV, hpV_surj, hpV_eqv, hSocG'⟩ :=
              exists_productAction_of_proper_proj hSocMin hCent hReg e act hact hNker hTrans hi₀
            exact Or.inr (Or.inr (Or.inr ⟨inferInstance, inferInstance, hQ, hSocMin, hSocUniq, hReg,
              ℓ, d, T, e, act, H, G', hℓ2, hd, hTnonab, hTrans, hact, hPrimH, hASH, hSocH,
              eG, pV, hpV_surj, hpV_eqv, hSocG'⟩))
          · push Not at hProp
            let H : Subgroup (Fin ℓ → T) :=
              ((MulAction.stabilizer G v₀).subgroupOf (Subgroup.socle G)).map e.toMonoidHom
            have hsurj : ∀ (i : Fin ℓ) (t : T), ∃ h ∈ H, h i = t := fun i t ↦ by
              have hmem : t ∈ ((Pi.evalMonoidHom (fun _ : Fin ℓ ↦ T) i).comp
                  (e.toMonoidHom.comp
                    ((MulAction.stabilizer G v₀).subgroupOf (Subgroup.socle G)).subtype)).range :=
                (hProp i) ▸ Subgroup.mem_top t
              obtain ⟨⟨n, hn⟩, hnt⟩ := hmem
              exact ⟨e n, ⟨n, hn, rfl⟩, hnt⟩
            obtain ⟨S, rep, ψ, hrep_self, hψ, hrep_iff, hbij⟩ :=
              exists_diagReps_of_subdirect H hsurj
            have hSne : S.Nonempty := ⟨(rep ⟨0, by omega⟩).1, (rep ⟨0, by omega⟩).2⟩
            by_cases hS1 : S.card = 1
            · obtain ⟨s₀, hS_eq⟩ := Finset.card_eq_one.mp hS1
              have hrep_eq : ∀ i : Fin ℓ, (rep i).1 = s₀ := fun i ↦
                Finset.mem_singleton.mp (hS_eq ▸ (rep i).2)
              have hψ' : ∀ (i : Fin ℓ) (n : Subgroup.socle G),
                  n.1 ∈ MulAction.stabilizer G v₀ → e n i = ψ i (e n s₀) := fun i n hn ↦ by
                have h := hψ i (e n) ⟨n, hn, rfl⟩
                rwa [hrep_eq i] at h
              have hsurj_full : ∀ t : T, ∃ n : Subgroup.socle G,
                  n.1 ∈ MulAction.stabilizer G v₀ ∧ e n s₀ = t := fun t ↦ by
                obtain ⟨_, ⟨n, hn, rfl⟩, hnt⟩ := hsurj s₀ t
                exact ⟨n, hn, hnt⟩
              exact False.elim (hZStar T <|
                PaperLib.PraegerSocle.exists_isolatedInvolution_of_single_minNormal_fullDiag
                  hconn hcard v₀ φ hφ h2loc hSocMin hℓ2 e s₀ ψ hψ' hsurj_full)
            · have hS2 : 2 ≤ S.card := by
                have h1 : 1 ≤ S.card := Finset.Nonempty.card_pos hSne
                omega
              have hψ' : ∀ (i : Fin ℓ) (n : Subgroup.socle G),
                  n.1 ∈ MulAction.stabilizer G v₀ → e n i = ψ i (e n (rep i).1) :=
                fun i n hn ↦ hψ i (e n) ⟨n, hn, rfl⟩
              exact False.elim (
                PaperLib.PraegerSocle.not_single_minNormal_diag_compound_of_twoArc hconn hcard v₀ φ
                  hφ h2loc hSocMin e rep ψ hS2 hrep_self hψ' hrep_iff hbij)
    · push Not at hAll
      obtain ⟨N, hN, hNM⟩ := hAll
      have hne : M ≠ N := Ne.symm hNM
      by_cases hℓ1 : ℓ = 1
      · subst hℓ1
        exact False.elim (hZStar T <|
          PaperLib.PraegerSocle.exists_isolatedInvolution_of_two_minNormal_simple hconn hcard v₀ φ
            hφ h2loc hM hN hne (eM.trans (finOnePiEquiv T)))
      · exact False.elim (PaperLib.PraegerSocle.not_two_minNormal_compound_of_twoArc hconn hcard v₀
          φ hφ h2loc hM hN hne (by omega) eM)

end PraegerSocle
