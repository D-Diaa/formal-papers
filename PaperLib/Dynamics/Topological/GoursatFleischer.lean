module

public import PaperLib.Dynamics.Topological.AbelianPeriodicDensity
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Subgroup.Simple

import Mathlib.Data.Rat.Defs
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Minimal Normal Subgroups, $\mathbb{Z}^d$ Congruence Separation, and Goursat–Fleischer Structure

This module establishes the finite-group and $\mathbb{Z}^d$-lattice structural lemmas used in the
non-abelian finite-alphabet step of the Kitchens–Schmidt periodic-point density theorem
(Kitchens–Schmidt 1989, Theorem 7.2 and Proposition 7.3):

1. **Minimal normal subgroup decomposition** (`exists_minimal_normal_decomp`): every finite
   nontrivial group $F$ possesses a minimal nontrivial normal subgroup $N \trianglelefteq F$
   isomorphic to a finite direct power $S^r$ ($r \ge 1$) of a finite simple group $S$.
2. **$\mathbb{Z}^d$-subgroup saturation and separation** (`exists_powSubgroup_inf_le`,
   `exists_notMem_powSubgroup_sup`): Noetherianity of $\mathbb{Z}^d$ and $\mathbb{Q}$-linear
   separation produce congruence subgroups `powSubgroup d K` controlling finite-index subgroups
   and separating points from arbitrary subgroups of $\mathbb{Z}^d$.
3. **Goursat–Fleischer structure lemma** (`goursat_fleischer_closed`): every closed subgroup
   $H \le S^I$ with surjective coordinate projections onto a finite non-abelian simple group $S$
   projects onto the full product $S^\Omega$ over the coordinate equivalence classes
   $\Omega = I / {\sim}$ linked by automorphisms of $S$.

## Main declarations

- `PaperLib.Dynamics.Topological.exists_minimal_normal_decomp`
- `PaperLib.Dynamics.Topological.exists_powSubgroup_inf_le`
- `PaperLib.Dynamics.Topological.exists_notMem_powSubgroup_sup`
- `PaperLib.Dynamics.Topological.coordRel`
- `PaperLib.Dynamics.Topological.coordRel_equivalence`
- `PaperLib.Dynamics.Topological.goursat_fleischer_closed`

## References

- Bruce Kitchens and Klaus Schmidt, *Automorphisms of compact groups*, Ergodic Theory Dynam.
  Systems **9** (1989), 691–735, Theorem 7.2 and Proposition 7.3.
- Klaus Schmidt, *Dynamical Systems of Algebraic Origin*, Progress in Mathematics **128**,
  Birkhäuser, Basel, 1995.
-/

public section

open Filter Function Set Topology

namespace PaperLib.Dynamics.Topological

/-! ### Section 1: Minimal Normal Subgroup Decomposition of Finite Groups -/

section MinimalNormal

/-- Conjugation by $g \in F$ as a group automorphism of a normal subgroup $N \trianglelefteq F$. -/
private def conjNormalAut {F : Type*} [Group F] (N : Subgroup F) [N.Normal] (g : F) : N ≃* N where
  toFun n := ⟨g * n.1 * g⁻¹, ‹N.Normal›.conj_mem n.1 n.2 g⟩
  invFun n := ⟨g⁻¹ * n.1 * g, by simpa using ‹N.Normal›.conj_mem n.1 n.2 g⁻¹⟩
  left_inv n := Subtype.ext (by group)
  right_inv n := Subtype.ext (by group)
  map_mul' a b := Subtype.ext (by
    change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹)
    group)

/-- A subgroup of a finite group with the same cardinality as an ambient subgroup equals it. -/
theorem subgroup_eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} (hAB : A ≤ B) (hcard : Nat.card A = Nat.card B) : A = B := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hsub : (A : Set G).toFinset ⊆ (B : Set G).toFinset := fun x hx ↦
    Set.mem_toFinset.mpr (hAB (Set.mem_toFinset.mp hx))
  have hle : (B : Set G).toFinset.card ≤ (A : Set G).toFinset.card := by
    rw [Set.toFinset_card, Set.toFinset_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card]
    exact hcard.ge
  have heq : (A : Set G).toFinset = (B : Set G).toFinset :=
    Finset.eq_of_subset_of_card_le hsub hle
  ext x
  have h := congrArg (x ∈ ·) heq
  simp only [Set.mem_toFinset, SetLike.mem_coe] at h
  exact iff_of_eq h

private lemma map_mulEquiv_normal {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (K : Subgroup G) [K.Normal] : (K.map e.toMonoidHom).Normal := by
  constructor
  rintro _ ⟨x, hx, rfl⟩ y
  refine ⟨e.symm y * x * (e.symm y)⁻¹, ‹K.Normal›.conj_mem x hx (e.symm y), ?_⟩
  simp

/-- Every finite nontrivial group $F$ contains a minimal nontrivial normal subgroup $N$ that is
isomorphic to a finite direct power $\mathrm{Fin}\, r \to S$ ($r \ge 1$) of a finite simple group
$S$. -/
theorem exists_minimal_normal_decomp (F : Type*) [Group F] [Finite F] [Nontrivial F] :
    ∃ (N : Subgroup F) (_ : N.Normal),
      N ≠ ⊥ ∧
      (∀ K : Subgroup F, K.Normal → K ≤ N → K = ⊥ ∨ K = N) ∧
      ∃ (S : Subgroup N) (_ : IsSimpleGroup S) (r : ℕ) (_ : 0 < r),
        Nonempty ((Fin r → S) ≃* N) := by
  classical
  have hN_ex : ∃ n : ℕ, ∃ N : Subgroup F, N.Normal ∧ N ≠ ⊥ ∧ Nat.card N = n :=
    ⟨Nat.card (⊤ : Subgroup F), ⊤, inferInstance, by
      intro h
      obtain ⟨x, hx⟩ := exists_ne (1 : F)
      have : x ∈ (⊥ : Subgroup F) := h ▸ Subgroup.mem_top x
      exact hx (Subgroup.mem_bot.mp this), rfl⟩
  let n₀ := Nat.find hN_ex
  obtain ⟨N, hN_norm, hN_ne, hN_card⟩ := Nat.find_spec hN_ex
  have hN_min : ∀ K : Subgroup F, K.Normal → K ≤ N → K = ⊥ ∨ K = N := by
    intro K hK_norm hKN
    by_cases hK : K = ⊥
    · exact Or.inl hK
    · right
      have hge : n₀ ≤ Nat.card K := Nat.find_min' hN_ex ⟨K, hK_norm, hK, rfl⟩
      have hle : Nat.card K ≤ Nat.card N :=
        Nat.card_le_card_of_injective (Subgroup.inclusion hKN) (Subgroup.inclusion_injective hKN)
      exact subgroup_eq_of_le_of_card_eq hKN (le_antisymm hle (hN_card.symm ▸ hge))
  have hN_nontriv : Nontrivial N := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    apply hN_ne
    ext x
    simp only [Subgroup.mem_bot]
    exact ⟨fun hx ↦ congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) 1),
      fun hx ↦ hx ▸ N.one_mem⟩
  have hS_ex : ∃ m : ℕ, ∃ S : Subgroup N, S.Normal ∧ S ≠ ⊥ ∧ Nat.card S = m :=
    ⟨Nat.card (⊤ : Subgroup N), ⊤, inferInstance, by
      intro h
      obtain ⟨x, hx⟩ := exists_ne (1 : N)
      have : x ∈ (⊥ : Subgroup N) := h ▸ Subgroup.mem_top x
      exact hx (Subgroup.mem_bot.mp this), rfl⟩
  let m₀ := Nat.find hS_ex
  obtain ⟨S, hS_norm, hS_ne, hS_card⟩ := Nat.find_spec hS_ex
  have hS_min : ∀ K : Subgroup N, K.Normal → K ≤ S → K = ⊥ ∨ K = S := by
    intro K hK_norm hKS
    by_cases hK : K = ⊥
    · exact Or.inl hK
    · right
      have hge : m₀ ≤ Nat.card K := Nat.find_min' hS_ex ⟨K, hK_norm, hK, rfl⟩
      have hle : Nat.card K ≤ Nat.card S :=
        Nat.card_le_card_of_injective (Subgroup.inclusion hKS) (Subgroup.inclusion_injective hKS)
      exact subgroup_eq_of_le_of_card_eq hKS (le_antisymm hle (hS_card.symm ▸ hge))
  let conjSub : F → Subgroup N := fun g ↦ S.map (conjNormalAut N g).toMonoidHom
  have hconj_norm : ∀ g : F, (conjSub g).Normal := fun g ↦
    map_mulEquiv_normal (conjNormalAut N g) S
  have hconj_min : ∀ g : F, ∀ K : Subgroup N, K.Normal → K ≤ conjSub g → K = ⊥ ∨ K = conjSub g := by
    intro g K hK_norm hK_le
    let e := conjNormalAut N g
    let K' : Subgroup N := K.map e.symm.toMonoidHom
    have hK'_norm : K'.Normal := map_mulEquiv_normal e.symm K
    have hK'_le : K' ≤ S := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨s, hs, hxs⟩ := hK_le hx
      simpa [e, ← hxs] using hs
    rcases hS_min K' hK'_norm hK'_le with hbot | htop
    · left
      ext x
      simp only [Subgroup.mem_bot]
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ K.one_mem⟩
      have : e.symm x ∈ K' := ⟨x, hx, rfl⟩
      rw [hbot, Subgroup.mem_bot] at this
      exact (map_eq_one_iff e.symm e.symm.injective).mp this
    · right
      ext x
      refine ⟨fun hx ↦ hK_le hx, fun hx ↦ ?_⟩
      obtain ⟨s, hs, rfl⟩ := hx
      have : s ∈ K' := htop.symm ▸ hs
      obtain ⟨y, hy, hys⟩ := this
      have hy_eq : y = e s := by
        have h := congrArg e hys
        simpa [e] using h
      exact hy_eq ▸ hy
  have hsup_eq_top : (⨆ g : F, conjSub g) = ⊤ := by
    let M : Subgroup N := ⨆ g : F, conjSub g
    let M_F : Subgroup F := M.map N.subtype
    have hMF_le : M_F ≤ N := by
      rintro _ ⟨x, -, rfl⟩; exact x.2
    have hMF_norm : M_F.Normal := by
      constructor
      rintro _ ⟨x, hx, rfl⟩ g
      have hconj_le : M.map (conjNormalAut N g).toMonoidHom ≤ M := by
        refine Subgroup.map_le_iff_le_comap.mpr ?_
        refine iSup_le fun h ↦ ?_
        rintro _ ⟨s, hs, rfl⟩
        change conjNormalAut N g (conjNormalAut N h s) ∈ M
        have hcomp : conjNormalAut N g (conjNormalAut N h s) = conjNormalAut N (g * h) s :=
          Subtype.ext (by simp [conjNormalAut, mul_assoc])
        rw [hcomp]
        exact le_iSup conjSub (g * h) ⟨s, hs, rfl⟩
      exact ⟨conjNormalAut N g x, hconj_le ⟨x, hx, rfl⟩, rfl⟩
    have hMF_ne : M_F ≠ ⊥ := by
      intro hbot
      apply hS_ne
      ext x
      simp only [Subgroup.mem_bot]
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ S.one_mem⟩
      have hxM : x ∈ M := le_iSup conjSub 1 ⟨x, hx, Subtype.ext (by simp [conjNormalAut])⟩
      have hxF : x.1 ∈ M_F := ⟨x, hxM, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hxF
      exact Subtype.ext hxF
    have hMF_eq : M_F = N := (hN_min M_F hMF_norm hMF_le).resolve_left hMF_ne
    ext x
    simp only [Subgroup.mem_top, iff_true]
    have : x.1 ∈ M_F := hMF_eq.symm ▸ x.2
    obtain ⟨y, hy, hyx⟩ := this
    exact (Subtype.ext hyx) ▸ hy
  have hbuild : ∀ k : ℕ, ∀ (P : Subgroup N), P.Normal →
      Nat.card N - Nat.card P ≤ k →
      (∃ (r : ℕ) (hr : 0 < r) (e : (Fin r → S) ≃* P),
        ∀ s : S, (e (Pi.mulSingle ⟨0, hr⟩ s)).1 = s.1) →
      ∃ (r : ℕ) (hr : 0 < r) (e : (Fin r → S) ≃* N),
        ∀ s : S, e (Pi.mulSingle ⟨0, hr⟩ s) = s.1 := by
    intro k
    induction k with
    | zero =>
      intro P _ hdiff ⟨r, hr, e, he0⟩
      have hcard_le : Nat.card N ≤ Nat.card P := Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hdiff)
      have hcard_ge : Nat.card P ≤ Nat.card N :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      have hP_top : P = ⊤ :=
        subgroup_eq_of_le_of_card_eq le_top (by
          rw [Nat.card_congr Subgroup.topEquiv.toEquiv]; exact le_antisymm hcard_ge hcard_le)
      let eTop : P ≃* N :=
        { toFun := Subtype.val
          invFun := fun n ↦ ⟨n, hP_top.symm ▸ Subgroup.mem_top n⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
      exact ⟨r, hr, e.trans eTop, fun s ↦ he0 s⟩
    | succ k ih =>
      intro P hP_norm hdiff ⟨r, hr, e, he0⟩
      by_cases hP_top : P = ⊤
      · let eTop : P ≃* N :=
          { toFun := Subtype.val
            invFun := fun n ↦ ⟨n, hP_top.symm ▸ Subgroup.mem_top n⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl }
        exact ⟨r, hr, e.trans eTop, fun s ↦ he0 s⟩
      · have hex_g : ∃ g : F, ¬ conjSub g ≤ P := by
          by_contra hall
          push Not at hall
          have : (⨆ g : F, conjSub g) ≤ P := iSup_le hall
          rw [hsup_eq_top] at this
          exact hP_top (top_unique this)
        obtain ⟨g, hg⟩ := hex_g
        let R : Subgroup N := conjSub g
        have hR_norm : R.Normal := hconj_norm g
        have hRP_bot : R ⊓ P = ⊥ := by
          have hnorm_inf : (R ⊓ P).Normal := inferInstance
          rcases hconj_min g (R ⊓ P) hnorm_inf inf_le_left with hbot | htop
          · exact hbot
          · exfalso; exact hg (htop ▸ inf_le_right)
        have hcomm_PR : ∀ p ∈ P, ∀ q ∈ R, p * q = q * p := by
          intro p hp q hq
          have h1 : p * q * p⁻¹ * q⁻¹ ∈ R := by
            have : p * q * p⁻¹ ∈ R := hR_norm.conj_mem q hq p
            exact R.mul_mem this (R.inv_mem hq)
          have h2 : p * q * p⁻¹ * q⁻¹ ∈ P := by
            have : q * p⁻¹ * q⁻¹ ∈ P := hP_norm.conj_mem p⁻¹ (P.inv_mem hp) q
            have := P.mul_mem hp this
            simpa [mul_assoc] using this
          have h3 : p * q * p⁻¹ * q⁻¹ = 1 :=
            Subgroup.mem_bot.mp (hRP_bot ▸ ⟨h1, h2⟩)
          calc p * q = (p * q * p⁻¹ * q⁻¹) * (q * p) := by group
            _ = 1 * (q * p) := by rw [h3]
            _ = q * p := one_mul _
        let mulPR : P × R →* ↥(P ⊔ R) :=
          { toFun := fun pq ↦
              ⟨pq.1.1 * pq.2.1,
                Subgroup.mul_mem _ ((le_sup_left : P ≤ P ⊔ R) pq.1.2)
                  ((le_sup_right : R ≤ P ⊔ R) pq.2.2)⟩
            map_one' := Subtype.ext (mul_one 1)
            map_mul' := fun a b ↦ Subtype.ext (by
              change (a.1.1 * b.1.1) * (a.2.1 * b.2.1) = (a.1.1 * a.2.1) * (b.1.1 * b.2.1)
              have hc := hcomm_PR b.1.1 b.1.2 a.2.1 a.2.2
              calc a.1.1 * b.1.1 * (a.2.1 * b.2.1)
                  = a.1.1 * (b.1.1 * a.2.1) * b.2.1 := by group
                _ = a.1.1 * (a.2.1 * b.1.1) * b.2.1 := by rw [hc]
                _ = a.1.1 * a.2.1 * (b.1.1 * b.2.1) := by group) }
        have hmul_inj : Function.Injective mulPR := by
          intro a b hab
          have hval : a.1.1 * a.2.1 = b.1.1 * b.2.1 := congrArg Subtype.val hab
          have hmemP : b.1.1⁻¹ * a.1.1 ∈ P := P.mul_mem (P.inv_mem b.1.2) a.1.2
          have hmemR : b.2.1 * a.2.1⁻¹ ∈ R := R.mul_mem b.2.2 (R.inv_mem a.2.2)
          have heq : b.1.1⁻¹ * a.1.1 = b.2.1 * a.2.1⁻¹ := by
            calc b.1.1⁻¹ * a.1.1 = b.1.1⁻¹ * (a.1.1 * a.2.1) * a.2.1⁻¹ := by group
              _ = b.1.1⁻¹ * (b.1.1 * b.2.1) * a.2.1⁻¹ := by rw [hval]
              _ = b.2.1 * a.2.1⁻¹ := by group
          have h1 : b.1.1⁻¹ * a.1.1 = 1 :=
            Subgroup.mem_bot.mp (hRP_bot ▸ ⟨heq ▸ hmemR, hmemP⟩)
          have h2 : b.2.1 * a.2.1⁻¹ = 1 := heq ▸ h1
          exact Prod.ext (Subtype.ext (inv_mul_eq_one.mp h1).symm)
            (Subtype.ext (mul_inv_eq_one.mp h2).symm)
        have hmul_surj : Function.Surjective mulPR := by
          intro x
          have hx : x.1 ∈ (P ⊔ R : Subgroup N) := x.2
          have hPR_set : P ⊔ R = mulPR.range.map (P ⊔ R).subtype := by
            refine le_antisymm (sup_le ?_ ?_) ?_
            · intro p hp
              exact ⟨⟨p, (le_sup_left : P ≤ P ⊔ R) hp⟩,
                ⟨(⟨p, hp⟩, 1), Subtype.ext (mul_one p)⟩, rfl⟩
            · intro q hq
              exact ⟨⟨q, (le_sup_right : R ≤ P ⊔ R) hq⟩,
                ⟨(1, ⟨q, hq⟩), Subtype.ext (one_mul q)⟩, rfl⟩
            · rintro _ ⟨y, -, rfl⟩; exact y.2
          have hx' : x.1 ∈ mulPR.range.map (P ⊔ R).subtype := hPR_set ▸ hx
          obtain ⟨y, ⟨pq, hpq⟩, hyx⟩ := hx'
          exact ⟨pq, Subtype.ext (hpq ▸ hyx)⟩
        let ePR : P × R ≃* ↥(P ⊔ R) := MulEquiv.ofBijective mulPR ⟨hmul_inj, hmul_surj⟩
        let eSR : S ≃* R :=
          { toFun := fun s ↦ ⟨conjNormalAut N g s.1, ⟨s.1, s.2, rfl⟩⟩
            invFun := fun q ↦ ⟨(conjNormalAut N g).symm q.1, by
              obtain ⟨s, hs, hsq⟩ := q.2
              simpa [← hsq] using hs⟩
            left_inv := fun s ↦ Subtype.ext ((conjNormalAut N g).symm_apply_apply s.1)
            right_inv := fun q ↦ Subtype.ext ((conjNormalAut N g).apply_symm_apply q.1)
            map_mul' := fun a b ↦ Subtype.ext (map_mul (conjNormalAut N g) a.1 b.1) }
        let eFin : (Fin (r + 1) → S) ≃* (Fin r → S) × S :=
          { toFun := fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last r))
            invFun := fun p ↦ Fin.snoc p.1 p.2
            left_inv := fun f ↦ by
              ext i
              refine Fin.lastCases ?_ ?_ i
              · simp [Fin.snoc_last]
              · intro j; simp [Fin.snoc_castSucc]
            right_inv := fun ⟨f, s⟩ ↦ Prod.ext (by ext i; simp [Fin.snoc_castSucc])
              (by simp [Fin.snoc_last])
            map_mul' := fun _ _ ↦ rfl }
        let e' : (Fin (r + 1) → S) ≃* ↥(P ⊔ R) :=
          eFin.trans ((e.prodCongr eSR).trans ePR)
        have he'0 : ∀ s : S, (e' (Pi.mulSingle ⟨0, Nat.succ_pos r⟩ s)).1 = s.1 := by
          intro s
          change (e (fun i : Fin r ↦
            Pi.mulSingle (M := fun _ : Fin (r + 1) ↦ S) ⟨0, Nat.succ_pos r⟩ s i.castSucc)).1 *
            (eSR (Pi.mulSingle (M := fun _ : Fin (r + 1) ↦ S)
              ⟨0, Nat.succ_pos r⟩ s (Fin.last r))).1 = s.1
          have h1 : (fun i : Fin r ↦
              Pi.mulSingle (M := fun _ : Fin (r + 1) ↦ S) ⟨0, Nat.succ_pos r⟩ s i.castSucc) =
              Pi.mulSingle (M := fun _ : Fin r ↦ S) ⟨0, hr⟩ s := by
            ext i
            by_cases hi : i = ⟨0, hr⟩
            · subst hi
              have hc : (⟨0, hr⟩ : Fin r).castSucc = ⟨0, Nat.succ_pos r⟩ := rfl
              rw [hc, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
            · have hne : i.castSucc ≠ (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) := fun h ↦
                hi (Fin.ext (congrArg (Fin.val : Fin (r + 1) → ℕ) h))
              rw [Pi.mulSingle_eq_of_ne hne, Pi.mulSingle_eq_of_ne hi]
          have h2 : Pi.mulSingle (M := fun _ : Fin (r + 1) ↦ S)
              ⟨0, Nat.succ_pos r⟩ s (Fin.last r) = 1 := by
            have hne : Fin.last r ≠ (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) := fun h ↦
              Nat.ne_of_gt hr (congrArg (Fin.val : Fin (r + 1) → ℕ) h)
            exact Pi.mulSingle_eq_of_ne (M := fun _ : Fin (r + 1) ↦ S) hne s
          rw [h1, h2, map_one, OneMemClass.coe_one, mul_one, he0]
        have hPR_norm : (P ⊔ R).Normal := Subgroup.sup_normal P R
        have hcard_lt : Nat.card P < Nat.card ↥(P ⊔ R) := by
          have hPR_card : Nat.card ↥(P ⊔ R) = Nat.card P * Nat.card R := by
            rw [← Nat.card_prod]
            exact Nat.card_congr ePR.symm.toEquiv
          have hP_pos : 0 < Nat.card P := Nat.card_pos
          have hR_gt : 1 < Nat.card R := by
            have hR_ne : R ≠ ⊥ := fun hbot ↦ hg (by change R ≤ P; rw [hbot]; exact bot_le)
            have hR_nontriv : Nontrivial R := by
              by_contra h
              rw [not_nontrivial_iff_subsingleton] at h
              apply hR_ne
              ext x
              simp only [Subgroup.mem_bot]
              exact ⟨fun hx ↦ congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : R) 1),
                fun hx ↦ hx ▸ R.one_mem⟩
            exact Finite.one_lt_card
          rw [hPR_card]
          exact lt_mul_of_one_lt_right hP_pos hR_gt
        have hdiff' : Nat.card N - Nat.card ↥(P ⊔ R) ≤ k := by omega
        exact ih (P ⊔ R) hPR_norm hdiff' ⟨r + 1, Nat.succ_pos r, e', he'0⟩
  let e1 : (Fin 1 → S) ≃* S :=
    { toFun := fun f ↦ f 0
      invFun := fun s _ ↦ s
      left_inv := fun f ↦ by ext i; rw [Subsingleton.elim i 0]
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  obtain ⟨r, hr, e, he0⟩ := hbuild (Nat.card N) S hS_norm (Nat.sub_le _ _)
    ⟨1, zero_lt_one, e1, fun s ↦ by
      change (Pi.mulSingle (M := fun _ : Fin 1 ↦ S) (⟨0, zero_lt_one⟩ : Fin 1) s 0).1 = s.1
      simp⟩
  have hS_nontriv : Nontrivial S := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    apply hS_ne
    ext x
    simp only [Subgroup.mem_bot]
    exact ⟨fun hx ↦ congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : S) 1),
      fun hx ↦ hx ▸ S.one_mem⟩
  have hS_simple : IsSimpleGroup S := by
    refine ⟨fun K hK_norm ↦ ?_⟩
    let K_fin : Subgroup (Fin r → S) :=
      { carrier := {f | f ⟨0, hr⟩ ∈ K ∧ ∀ i : Fin r, i ≠ ⟨0, hr⟩ → f i = 1}
        one_mem' := ⟨K.one_mem, fun _ _ ↦ rfl⟩
        mul_mem' := fun ⟨ha0, ha⟩ ⟨hb0, hb⟩ ↦
          ⟨K.mul_mem ha0 hb0, fun i hi ↦ by simp [ha i hi, hb i hi]⟩
        inv_mem' := fun ⟨ha0, ha⟩ ↦
          ⟨K.inv_mem ha0, fun i hi ↦ by simp [ha i hi]⟩ }
    have hKfin_norm : K_fin.Normal := by
      constructor
      intro f ⟨hf0, hf⟩ g
      refine ⟨hK_norm.conj_mem (f ⟨0, hr⟩) hf0 (g ⟨0, hr⟩), fun i hi ↦ ?_⟩
      change g i * f i * (g i)⁻¹ = 1
      rw [hf i hi, mul_one, mul_inv_cancel]
    let K_N : Subgroup N := K_fin.map e.toMonoidHom
    have hKN_norm : K_N.Normal := map_mulEquiv_normal e K_fin
    have hKN_le : K_N ≤ S := by
      rintro _ ⟨f, ⟨hf0, hf⟩, rfl⟩
      change e f ∈ S
      have hf_eq : f = Pi.mulSingle (M := fun _ : Fin r ↦ S) ⟨0, hr⟩ (f ⟨0, hr⟩) := by
        ext i
        by_cases hi : i = ⟨0, hr⟩
        · subst hi; simp
        · simp [hi, hf i hi]
      rw [hf_eq, he0]
      exact (f ⟨0, hr⟩).2
    rcases hS_min K_N hKN_norm hKN_le with hbot | htop
    · left
      ext s
      simp only [Subgroup.mem_bot]
      refine ⟨fun hs ↦ ?_, fun hs ↦ hs ▸ K.one_mem⟩
      have hmem : e (Pi.mulSingle ⟨0, hr⟩ s) ∈ K_N :=
        ⟨Pi.mulSingle ⟨0, hr⟩ s, ⟨by simp [hs], fun i hi ↦ by simp [hi]⟩, rfl⟩
      rw [hbot, Subgroup.mem_bot, he0] at hmem
      exact Subtype.ext hmem
    · right
      ext s
      simp only [Subgroup.mem_top, iff_true]
      have hmem : s.1 ∈ K_N := htop.symm ▸ s.2
      obtain ⟨f, ⟨hf0, hf⟩, hfe⟩ := hmem
      change e f = s.1 at hfe
      have hf_eq : f = Pi.mulSingle (M := fun _ : Fin r ↦ S) ⟨0, hr⟩ (f ⟨0, hr⟩) := by
        ext i
        by_cases hi : i = ⟨0, hr⟩
        · subst hi; simp
        · simp [hi, hf i hi]
      rw [hf_eq, he0] at hfe
      exact (Subtype.ext hfe) ▸ hf0
  exact ⟨N, hN_norm, hN_ne, hN_min, S, hS_simple, r, hr, ⟨e⟩⟩

end MinimalNormal

/-! ### Section 2: Saturation and Separation for Subgroups of $\mathbb{Z}^d$ -/

section ZdSubgroups

/-- Rational saturation of an additive subgroup $B' \le \mathbb{Z}^d$: there exists $L > 0$ such
that $L \cdot v \in B'$ whenever $n \cdot v \in B'$ for some $n > 0$. -/
private lemma exists_saturation_mult {d : ℕ} (B' : AddSubgroup (Fin d → ℤ)) :
    ∃ L : ℕ, 0 < L ∧ ∀ (v : Fin d → ℤ) (n : ℕ), 0 < n → (n : ℤ) • v ∈ B' → (L : ℤ) • v ∈ B' := by
  classical
  let Bsat : Submodule ℤ (Fin d → ℤ) :=
    { carrier := {v | ∃ n : ℕ, 0 < n ∧ (n : ℤ) • v ∈ B'}
      add_mem' := by
        rintro a b ⟨n₁, hn₁, ha⟩ ⟨n₂, hn₂, hb⟩
        refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, ?_⟩
        have h1 : ((n₁ * n₂ : ℕ) : ℤ) • a = (n₂ : ℤ) • ((n₁ : ℤ) • a) := by
          push_cast; rw [mul_comm, mul_smul]
        have h2 : ((n₁ * n₂ : ℕ) : ℤ) • b = (n₁ : ℤ) • ((n₂ : ℤ) • b) := by
          push_cast; rw [mul_smul]
        rw [smul_add, h1, h2]
        exact B'.add_mem (zsmul_mem ha _) (zsmul_mem hb _)
      zero_mem' := ⟨1, zero_lt_one, by simp⟩
      smul_mem' := by
        rintro c v ⟨n, hn, hv⟩
        refine ⟨n, hn, ?_⟩
        rw [smul_comm]
        exact zsmul_mem hv c }
  have hfg : Bsat.FG := IsNoetherian.noetherian Bsat
  obtain ⟨S, hS⟩ := hfg
  have hS_mem : ∀ s : S, ∃ n : ℕ, 0 < n ∧ (n : ℤ) • s.1 ∈ B' := fun s ↦ by
    have : s.1 ∈ Bsat := hS ▸ Submodule.subset_span s.2
    exact this
  let nOf : S → ℕ := fun s ↦ (hS_mem s).choose
  have hnOf_pos : ∀ s : S, 0 < nOf s := fun s ↦ (hS_mem s).choose_spec.1
  have hnOf_mem : ∀ s : S, (nOf s : ℤ) • s.1 ∈ B' := fun s ↦ (hS_mem s).choose_spec.2
  let L : ℕ := ∏ s : S, nOf s
  have hL_pos : 0 < L := Finset.prod_pos fun s _ ↦ hnOf_pos s
  refine ⟨L, hL_pos, fun v n hn hv ↦ ?_⟩
  have hv_mem : v ∈ Submodule.span ℤ (S : Set (Fin d → ℤ)) := hS.symm ▸ ⟨n, hn, hv⟩
  refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ by rw [smul_add]; exact B'.add_mem hx hy)
    (fun c x _ hx ↦ by rw [smul_comm]; exact zsmul_mem hx c) hv_mem
  have hdvd : nOf ⟨x, hx⟩ ∣ L := Finset.dvd_prod_of_mem nOf (Finset.mem_univ (⟨x, hx⟩ : S))
  obtain ⟨q, hq⟩ := hdvd
  have hcast : (L : ℤ) • x = (q : ℤ) • ((nOf ⟨x, hx⟩ : ℤ) • x) := by
    rw [hq]; push_cast; rw [mul_comm, mul_smul]
  rw [hcast]
  exact zsmul_mem (hnOf_mem ⟨x, hx⟩) _

private lemma exists_pow_of_mem_powSubgroup {d K : ℕ} {g : Multiplicative (Fin d → ℤ)}
    (hg : g ∈ powSubgroup d K) : ∃ x : Multiplicative (Fin d → ℤ), x ^ K = g := by
  rw [mem_powSubgroup] at hg
  refine ⟨Multiplicative.ofAdd fun i ↦ Multiplicative.toAdd g i / (K : ℤ), ?_⟩
  apply Multiplicative.toAdd.injective
  ext i
  rw [toAdd_pow, toAdd_ofAdd, Pi.smul_apply, nsmul_eq_mul]
  exact Int.mul_ediv_cancel' (hg i)

/-- If $A \le B \le \mathbb{Z}^d$ and $[B : A] < \infty$, then there exists $K > 0$ such that
$\mathrm{powSubgroup}(d, K) \cap B \le A$. -/
theorem exists_powSubgroup_inf_le {d : ℕ}
    (A B : Subgroup (Multiplicative (Fin d → ℤ))) (_hAB : A ≤ B)
    (hfin : Finite (B ⧸ A.subgroupOf B)) :
    ∃ K : ℕ, 0 < K ∧ powSubgroup d K ⊓ B ≤ A := by
  let _ : Fintype (B ⧸ A.subgroupOf B) := Fintype.ofFinite _
  let B' : AddSubgroup (Fin d → ℤ) :=
    { carrier := {v | Multiplicative.ofAdd v ∈ B}
      zero_mem' := B.one_mem
      add_mem' := fun ha hb ↦ B.mul_mem ha hb
      neg_mem' := fun ha ↦ B.inv_mem ha }
  obtain ⟨L, hL_pos, hL⟩ := exists_saturation_mult B'
  let m : ℕ := Fintype.card (B ⧸ A.subgroupOf B)
  have hm_pos : 0 < m := Fintype.card_pos
  refine ⟨L * m, Nat.mul_pos hL_pos hm_pos, fun g ⟨hgK, hgB⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := exists_pow_of_mem_powSubgroup hgK
  have hx_pow : ((L * m : ℕ) : ℤ) • Multiplicative.toAdd x ∈ B' := by
    change Multiplicative.ofAdd (((L * m : ℕ) : ℤ) • Multiplicative.toAdd x) ∈ B
    have hpow_eq : Multiplicative.ofAdd (((L * m : ℕ) : ℤ) • Multiplicative.toAdd x) =
        x ^ (L * m) := by
      rw [ofAdd_zsmul, ofAdd_toAdd, zpow_natCast]
    exact hpow_eq ▸ hgB
  have hxL_B : x ^ L ∈ B := by
    have := hL (Multiplicative.toAdd x) (L * m) (Nat.mul_pos hL_pos hm_pos) hx_pow
    change Multiplicative.ofAdd ((L : ℤ) • Multiplicative.toAdd x) ∈ B at this
    have hpow_eq : Multiplicative.ofAdd ((L : ℤ) • Multiplicative.toAdd x) = x ^ L := by
      rw [ofAdd_zsmul, ofAdd_toAdd, zpow_natCast]
    exact hpow_eq ▸ this
  let y : B := ⟨x ^ L, hxL_B⟩
  have hy_pow : (QuotientGroup.mk y : B ⧸ A.subgroupOf B) ^ m = 1 := pow_card_eq_one
  have hy_mem : y ^ m ∈ A.subgroupOf B := by
    rw [← QuotientGroup.eq_one_iff]
    simpa [QuotientGroup.mk_pow] using hy_pow
  change ((x ^ L) ^ m) ∈ A at hy_mem
  rwa [pow_mul]

/-- For any subgroup $B \le \mathbb{Z}^d$ and any $g \notin B$, there exists $K > 0$ such that
$g \notin \mathrm{powSubgroup}(d, K) \vee B$. -/
theorem exists_notMem_powSubgroup_sup {d : ℕ}
    (B : Subgroup (Multiplicative (Fin d → ℤ))) (g : Multiplicative (Fin d → ℤ)) (hg : g ∉ B) :
    ∃ K : ℕ, 0 < K ∧ g ∉ powSubgroup d K ⊔ B := by
  let B' : AddSubgroup (Fin d → ℤ) :=
    { carrier := {v | Multiplicative.ofAdd v ∈ B}
      zero_mem' := B.one_mem
      add_mem' := fun ha hb ↦ B.mul_mem ha hb
      neg_mem' := fun ha ↦ B.inv_mem ha }
  let v : Fin d → ℤ := Multiplicative.toAdd g
  have hv_not : v ∉ B' := fun hv ↦ hg (by simpa [B', v] using hv)
  obtain ⟨L, hL_pos, hL⟩ := exists_saturation_mult B'
  by_cases hsat : ∃ n : ℕ, 0 < n ∧ (n : ℤ) • v ∈ B'
  · obtain ⟨n, hn_pos, hnv⟩ := hsat
    refine ⟨L, hL_pos, fun hmem ↦ hv_not ?_⟩
    rw [Subgroup.mem_sup] at hmem
    obtain ⟨p, hp, b, hb, hpb⟩ := hmem
    obtain ⟨x, rfl⟩ := exists_pow_of_mem_powSubgroup hp
    have hsub : v - (L : ℤ) • Multiplicative.toAdd x ∈ B' := by
      change Multiplicative.ofAdd (v - (L : ℤ) • Multiplicative.toAdd x) ∈ B
      have h1 : Multiplicative.ofAdd (v - (L : ℤ) • Multiplicative.toAdd x) = g * (x ^ L)⁻¹ := by
        rw [sub_eq_add_neg, ofAdd_add, ofAdd_neg, ofAdd_zsmul, ofAdd_toAdd, ofAdd_toAdd,
          zpow_natCast]
      rw [h1, ← hpb]
      have hcomm : x ^ L * b * (x ^ L)⁻¹ = b := by
        rw [mul_comm (x ^ L) b, mul_assoc, mul_inv_cancel, mul_one]
      rw [hcomm]
      exact hb
    have hmul : (n : ℤ) • v - ((n * L : ℕ) : ℤ) • Multiplicative.toAdd x ∈ B' := by
      have h1 := zsmul_mem hsub (n : ℤ)
      have heq : (n : ℤ) • (v - (L : ℤ) • Multiplicative.toAdd x) =
          (n : ℤ) • v - ((n * L : ℕ) : ℤ) • Multiplicative.toAdd x := by
        rw [smul_sub, ← mul_smul]; push_cast; rfl
      exact heq ▸ h1
    have hx_sat : ((n * L : ℕ) : ℤ) • Multiplicative.toAdd x ∈ B' := by
      have := B'.sub_mem hnv hmul
      simpa using this
    have hxL : (L : ℤ) • Multiplicative.toAdd x ∈ B' :=
      hL (Multiplicative.toAdd x) (n * L) (Nat.mul_pos hn_pos hL_pos) hx_sat
    have := B'.add_mem hsub hxL
    simpa using this
  · let toQ : (Fin d → ℤ) → (Fin d → ℚ) := fun u i ↦ (u i : ℚ)
    let W : Submodule ℚ (Fin d → ℚ) := Submodule.span ℚ (toQ '' (B' : Set (Fin d → ℤ)))
    have hvQ_not : toQ v ∉ W := by
      intro hvQ
      have hex : ∀ w ∈ W, ∃ D : ℕ, 0 < D ∧ ∃ u ∈ B', ∀ i : Fin d, (D : ℚ) * w i = (u i : ℚ) := by
        intro w hw
        refine Submodule.span_induction (fun x hx ↦ ?_)
          ⟨1, zero_lt_one, 0, B'.zero_mem, fun _ ↦ by simp⟩
          (fun x y _ _ ⟨D₁, hD₁, u₁, hu₁, h1⟩ ⟨D₂, hD₂, u₂, hu₂, h2⟩ ↦ ?_)
          (fun q x _ ⟨D, hD, u, hu, h1⟩ ↦ ?_) hw
        · obtain ⟨u, hu, rfl⟩ := hx
          exact ⟨1, zero_lt_one, u, hu, fun i ↦ by simp [toQ]⟩
        · refine ⟨D₁ * D₂, Nat.mul_pos hD₁ hD₂,
            (D₂ : ℤ) • u₁ + (D₁ : ℤ) • u₂, B'.add_mem (zsmul_mem hu₁ _) (zsmul_mem hu₂ _),
            fun i ↦ ?_⟩
          have hrhs : ((((D₂ : ℤ) • u₁ + (D₁ : ℤ) • u₂) i : ℤ) : ℚ) =
              (D₂ : ℚ) * (u₁ i : ℚ) + (D₁ : ℚ) * (u₂ i : ℚ) := by
            change ((((D₂ : ℤ) * u₁ i + (D₁ : ℤ) * u₂ i : ℤ)) : ℚ) = _
            push_cast; rfl
          rw [hrhs]
          simp only [Pi.add_apply]
          push_cast
          calc (D₁ : ℚ) * (D₂ : ℚ) * (x i + y i)
              = (D₂ : ℚ) * ((D₁ : ℚ) * x i) + (D₁ : ℚ) * ((D₂ : ℚ) * y i) := by ring
            _ = (D₂ : ℚ) * (u₁ i : ℚ) + (D₁ : ℚ) * (u₂ i : ℚ) := by rw [h1 i, h2 i]
        · refine ⟨q.den * D, Nat.mul_pos q.pos hD, q.num • u, zsmul_mem hu q.num, fun i ↦ ?_⟩
          simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Nat.cast_mul]
          have hq : (q.den : ℚ) * q = (q.num : ℚ) := by
            rw [mul_comm]; exact Rat.mul_den_eq_num q
          calc (q.den : ℚ) * (D : ℚ) * (q * x i)
              = ((q.den : ℚ) * q) * ((D : ℚ) * x i) := by ring
            _ = (q.num : ℚ) * (u i : ℚ) := by rw [hq, h1 i]
      obtain ⟨D, hD_pos, u, hu, hDu⟩ := hex (toQ v) hvQ
      have heq : (D : ℤ) • v = u := by
        ext i
        have hq := hDu i
        simp only [toQ] at hq
        exact_mod_cast hq
      exact hsat ⟨D, hD_pos, heq ▸ hu⟩
    obtain ⟨φ, hφv, hW_ker⟩ := Submodule.exists_le_ker_of_notMem hvQ_not
    let D : ℕ := ∏ i : Fin d, (φ (Pi.single i (1 : ℚ))).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (φ (Pi.single i (1 : ℚ))).pos
    let c : Fin d → ℤ := fun i ↦
      (φ (Pi.single i (1 : ℚ))).num * (D / (φ (Pi.single i (1 : ℚ))).den : ℕ)
    have hc_eq : ∀ i : Fin d, (c i : ℚ) = (D : ℚ) * φ (Pi.single i (1 : ℚ)) := by
      intro i
      have hdvd : (φ (Pi.single i (1 : ℚ))).den ∣ D :=
        Finset.dvd_prod_of_mem (fun j ↦ (φ (Pi.single j (1 : ℚ))).den) (Finset.mem_univ i)
      have hden_ne : ((φ (Pi.single i (1 : ℚ))).den : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (φ (Pi.single i (1 : ℚ))).den_nz
      have hD_eq : (D : ℚ) =
          ((φ (Pi.single i (1 : ℚ))).den : ℚ) * ((D / (φ (Pi.single i (1 : ℚ))).den : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      have hnum : (φ (Pi.single i (1 : ℚ))).num =
          φ (Pi.single i (1 : ℚ)) * (φ (Pi.single i (1 : ℚ))).den :=
        (Rat.mul_den_eq_num _).symm
      simp only [c, Int.cast_mul, Int.cast_natCast]
      rw [hD_eq, hnum]; ring
    have hlin : ∀ u : Fin d → ℤ, ((∑ i : Fin d, c i * u i : ℤ) : ℚ) = (D : ℚ) * φ (toQ u) := by
      intro u
      have hu_eq : toQ u = ∑ i : Fin d, (u i : ℚ) • Pi.single i (1 : ℚ) := by
        ext j; simp [toQ, Pi.single_apply]
      rw [hu_eq, map_sum, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, hc_eq i]; ring
    let m : ℤ := ∑ i : Fin d, c i * v i
    have hm_ne : m ≠ 0 := by
      intro hm0
      have hq : (D : ℚ) * φ (toQ v) = 0 := by
        rw [← hlin v]; exact_mod_cast hm0
      have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      exact hφv ((mul_eq_zero.mp hq).resolve_left hD_ne)
    let K : ℕ := m.natAbs + 1
    have hK_pos : 0 < K := Nat.succ_pos _
    refine ⟨K, hK_pos, fun hmem ↦ ?_⟩
    rw [Subgroup.mem_sup] at hmem
    obtain ⟨p, hp, b, hb, hpb⟩ := hmem
    obtain ⟨x, rfl⟩ := exists_pow_of_mem_powSubgroup hp
    have hb_mem : Multiplicative.toAdd b ∈ B' := by simpa [B'] using hb
    have hφb : φ (toQ (Multiplicative.toAdd b)) = 0 :=
      LinearMap.mem_ker.mp (hW_ker (Submodule.subset_span ⟨Multiplicative.toAdd b, hb_mem, rfl⟩))
    have hcb : ∑ i : Fin d, c i * Multiplicative.toAdd b i = 0 := by
      have := hlin (Multiplicative.toAdd b)
      rw [hφb, mul_zero] at this
      exact_mod_cast this
    have hv_eq : v = (K : ℤ) • Multiplicative.toAdd x + Multiplicative.toAdd b := by
      have := congrArg Multiplicative.toAdd hpb.symm
      simpa [v, toAdd_mul, toAdd_pow] using this
    have hm_eq : m = (K : ℤ) * ∑ i : Fin d, c i * Multiplicative.toAdd x i := by
      dsimp only [m]
      rw [hv_eq]
      calc ∑ i : Fin d, c i * ((K : ℤ) • Multiplicative.toAdd x + Multiplicative.toAdd b) i
          = (∑ i : Fin d, (K : ℤ) * (c i * Multiplicative.toAdd x i)) +
              ∑ i : Fin d, c i * Multiplicative.toAdd b i := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change c i * ((K : ℤ) * Multiplicative.toAdd x i + Multiplicative.toAdd b i) = _
            ring
        _ = (K : ℤ) * ∑ i : Fin d, c i * Multiplicative.toAdd x i := by
            rw [hcb, add_zero, Finset.mul_sum]
    have hdvd : K ∣ m.natAbs := by
      have h1 : (K : ℤ) ∣ m := ⟨∑ i : Fin d, c i * Multiplicative.toAdd x i, hm_eq⟩
      exact Int.natCast_dvd.mp h1
    have hle : K ≤ m.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hm_ne) hdvd
    omega

end ZdSubgroups

/-! ### Section 3: Goursat–Fleischer Structure Lemma for Non-Abelian Simple Direct Products -/

section GoursatFleischer

/-- Coordinate equivalence relation for a subgroup $H \le (I \to S)$: $i \sim j$ iff there exists
an automorphism $\alpha : S \simeq^* S$ such that $h(j) = \alpha(h(i))$ for all $h \in H$. -/
def coordRel {I S : Type*} [Group S] (H : Subgroup (I → S)) (i j : I) : Prop :=
  ∃ α : S ≃* S, ∀ h ∈ H, h j = α (h i)

/-- Unfolding lemma for `coordRel`. -/
theorem coordRel_iff {I S : Type*} [Group S] {H : Subgroup (I → S)} {i j : I} :
    coordRel H i j ↔ ∃ α : S ≃* S, ∀ h ∈ H, h j = α (h i) :=
  Iff.rfl

/-- The coordinate-linking relation `coordRel H` is an equivalence relation. -/
theorem coordRel_equivalence {I S : Type*} [Group S] (H : Subgroup (I → S)) :
    Equivalence (coordRel H) where
  refl i := ⟨MulEquiv.refl S, fun _ _ ↦ rfl⟩
  symm := fun ⟨α, hα⟩ ↦ ⟨α.symm, fun h hh ↦ by rw [hα h hh, α.symm_apply_apply]⟩
  trans := fun ⟨α, hα⟩ ⟨β, hβ⟩ ↦ ⟨α.trans β, fun h hh ↦ by rw [hβ h hh, hα h hh]; rfl⟩

/-- Finite-projection surjectivity (Goursat–Fleischer): if $S$ is a finite non-abelian simple
group and $H \le (I \to S)$ has surjective coordinate projections, then the projection of $H$
onto any finite set $T \subseteq I$ of pairwise inequivalent coordinates is surjective. -/
private lemma goursat_fleischer_finset {I S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnonab : ¬ ∀ a b : S, a * b = b * a)
    (H : Subgroup (I → S)) (hsurj : ∀ (i : I) (s : S), ∃ h ∈ H, h i = s)
    (T : Finset I) (hT : ∀ i ∈ T, ∀ j ∈ T, coordRel H i j → i = j) :
    ∀ f : T → S, ∃ h ∈ H, ∀ i : T, h i.1 = f i := by
  classical
  have hcenter : Subgroup.center S = ⊥ := by
    have hnorm : (Subgroup.center S).Normal := inferInstance
    rcases hnorm.eq_bot_or_eq_top with hbot | htop
    · exact hbot
    · exfalso
      apply hnonab
      intro a b
      have ha : a ∈ Subgroup.center S := htop.symm ▸ Subgroup.mem_top a
      exact (Subgroup.mem_center_iff.mp ha b).symm
  induction T using Finset.induction_on with
  | empty =>
    intro f
    exact ⟨1, H.one_mem, fun ⟨_, hi⟩ ↦ (Finset.notMem_empty _ hi).elim⟩
  | insert t₀ T' ht₀ ih =>
    have hT' : ∀ i ∈ T', ∀ j ∈ T', coordRel H i j → i = j := fun i hi j hj hrel ↦
      hT i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hrel
    have hih := ih hT'
    let K₀ : Subgroup S :=
      { carrier := {s : S | ∃ h ∈ H, h t₀ = s ∧ ∀ i ∈ T', h i = 1}
        one_mem' := ⟨1, H.one_mem, rfl, fun _ _ ↦ rfl⟩
        mul_mem' := by
          rintro s₁ s₂ ⟨h₁, hh₁, h1t, h1T⟩ ⟨h₂, hh₂, h2t, h2T⟩
          exact ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, by simp [h1t, h2t],
            fun i hi ↦ by simp [h1T i hi, h2T i hi]⟩
        inv_mem' := by
          rintro s ⟨h, hh, ht, hT_eq⟩
          exact ⟨h⁻¹, H.inv_mem hh, by simp [ht], fun i hi ↦ by simp [hT_eq i hi]⟩ }
    have hK₀_norm : K₀.Normal := by
      constructor
      rintro s ⟨h, hh, ht, hT_eq⟩ a
      obtain ⟨g, hg, hgt⟩ := hsurj t₀ a
      refine ⟨g * h * g⁻¹, H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg), ?_, fun i hi ↦ ?_⟩
      · simp [hgt, ht]
      · simp [hT_eq i hi]
    rcases hK₀_norm.eq_bot_or_eq_top with hbot | htop
    · exfalso
      have huniq : ∀ h₁ ∈ H, ∀ h₂ ∈ H, (∀ i ∈ T', h₁ i = h₂ i) → h₁ t₀ = h₂ t₀ := by
        intro h₁ hh₁ h₂ hh₂ heq
        have hmem : (h₁⁻¹ * h₂) t₀ ∈ K₀ :=
          ⟨h₁⁻¹ * h₂, H.mul_mem (H.inv_mem hh₁) hh₂, rfl, fun i hi ↦ by simp [heq i hi]⟩
        rw [hbot, Subgroup.mem_bot] at hmem
        change (h₁ t₀)⁻¹ * h₂ t₀ = 1 at hmem
        exact inv_mul_eq_one.mp hmem
      let φ_fun : (T' → S) → S := fun g ↦ (hih g).choose t₀
      have hφ_apply : ∀ h ∈ H, φ_fun (fun i : T' ↦ h i.1) = h t₀ := by
        intro h hh
        exact huniq _ (hih (fun i : T' ↦ h i.1)).choose_spec.1 h hh fun i hi ↦
          (hih (fun i : T' ↦ h i.1)).choose_spec.2 ⟨i, hi⟩
      let φ : (T' → S) →* S :=
        { toFun := φ_fun
          map_one' := hφ_apply 1 H.one_mem
          map_mul' := fun g₁ g₂ ↦ by
            obtain ⟨h₁, hh₁, h1eq⟩ := hih g₁
            obtain ⟨h₂, hh₂, h2eq⟩ := hih g₂
            have h12 : (fun i : T' ↦ (h₁ * h₂) i.1) = g₁ * g₂ := by
              ext i; simp [h1eq i, h2eq i]
            have h1' : (fun i : T' ↦ h₁ i.1) = g₁ := funext h1eq
            have h2' : (fun i : T' ↦ h₂ i.1) = g₂ := funext h2eq
            rw [← h12, hφ_apply (h₁ * h₂) (H.mul_mem hh₁ hh₂), ← h1', ← h2',
              hφ_apply h₁ hh₁, hφ_apply h₂ hh₂]
            rfl }
      have hφ_surj : Function.Surjective φ := by
        intro s
        obtain ⟨h, hh, hht⟩ := hsurj t₀ s
        exact ⟨fun i : T' ↦ h i.1, (hφ_apply h hh).trans hht⟩
      let mulSingleHom : T' → (S →* (T' → S)) := fun i ↦
        { toFun := fun s ↦ Pi.mulSingle (M := fun _ : T' ↦ S) i s
          map_one' := Pi.mulSingle_one i
          map_mul' := fun a b ↦ by
            ext k
            by_cases hk : k = i
            · subst hk; simp
            · simp [hk] }
      let φi : T' → (S →* S) := fun i ↦ φ.comp (mulSingleHom i)
      have hcomm_ij : ∀ i j : T', i ≠ j → ∀ a b : S, φi i a * φi j b = φi j b * φi i a := by
        intro i j hij a b
        change φ (Pi.mulSingle i a) * φ (Pi.mulSingle j b) =
          φ (Pi.mulSingle j b) * φ (Pi.mulSingle i a)
        rw [← map_mul, ← map_mul]
        congr 1
        ext k
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [hij.symm]
          · simp [hki, hkj]
      have hprod_decomp : ∀ (U : Finset T') (g : T' → S),
          (∀ i : T', i ∉ U → g i = 1) →
          (∀ i ∈ U, φi i = 1) → φ g = 1 := by
        intro U
        induction U using Finset.induction_on with
        | empty =>
          intro g hg _
          have hg1 : g = 1 := by ext i; exact hg i (Finset.notMem_empty i)
          rw [hg1, map_one]
        | insert u U' hu ihU =>
          intro g hg hall
          let g' : T' → S := Function.update g u 1
          have hg_eq : g = Pi.mulSingle u (g u) * g' := by
            ext k
            by_cases hk : k = u
            · subst hk; simp [g']
            · simp [g', hk]
          have hg'_supp : ∀ i : T', i ∉ U' → g' i = 1 := by
            intro i hi
            by_cases hiu : i = u
            · subst hiu; simp [g']
            · simp only [g', Function.update_of_ne hiu]
              exact hg i (by simp [hiu, hi])
          rw [hg_eq, map_mul]
          have h1 : φ (Pi.mulSingle u (g u)) = 1 := by
            change φi u (g u) = 1
            rw [hall u (Finset.mem_insert_self u U')]; rfl
          have h2 : φ g' = 1 := ihU g' hg'_supp fun i hi ↦ hall i (Finset.mem_insert_of_mem hi)
          rw [h1, h2, mul_one]
      have hex_ne : ∃ i₁ : T', φi i₁ ≠ 1 := by
        by_contra hall
        push Not at hall
        obtain ⟨s, hs⟩ := exists_ne (1 : S)
        obtain ⟨g, hg⟩ := hφ_surj s
        have h1 : φ g = 1 := hprod_decomp Finset.univ g
          (fun _ hi ↦ (hi (Finset.mem_univ _)).elim) (fun i _ ↦ hall i)
        exact hs (hg.symm.trans h1)
      obtain ⟨i₁, hi₁_ne⟩ := hex_ne
      have hi₁_inj : Function.Injective (φi i₁) := by
        rw [← MonoidHom.ker_eq_bot_iff]
        have hker_norm : (φi i₁).ker.Normal := inferInstance
        rcases hker_norm.eq_bot_or_eq_top with hbot' | htop'
        · exact hbot'
        · exfalso; apply hi₁_ne
          ext s
          exact MonoidHom.mem_ker.mp (htop'.symm ▸ Subgroup.mem_top s)
      have hi₁_surj : Function.Surjective (φi i₁) := Finite.surjective_of_injective hi₁_inj
      have hother_one : ∀ j : T', j ≠ i₁ → φi j = 1 := by
        intro j hj
        ext s
        have hmem : φi j s ∈ Subgroup.center S := by
          rw [Subgroup.mem_center_iff]
          intro t
          obtain ⟨a, rfl⟩ := hi₁_surj t
          exact hcomm_ij i₁ j hj.symm a s
        rw [hcenter, Subgroup.mem_bot] at hmem
        exact hmem
      have hφ_eq_i₁ : ∀ g : T' → S, φ g = φi i₁ (g i₁) := by
        intro g
        let g' : T' → S := Function.update g i₁ 1
        have hg_eq : g = Pi.mulSingle i₁ (g i₁) * g' := by
          ext k
          by_cases hk : k = i₁
          · subst hk; simp [g']
          · simp [g', hk]
        have hg'_supp : ∀ j : T', j ∉ Finset.univ.erase i₁ → g' j = 1 := by
          intro j hj
          have hjeq : j = i₁ := by
            by_contra hne
            exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
          subst hjeq; simp [g']
        have hrest1 : φ g' = 1 := hprod_decomp (Finset.univ.erase i₁) g' hg'_supp
          fun j hj ↦ hother_one j (Finset.mem_erase.mp hj).1
        calc φ g = φ (Pi.mulSingle i₁ (g i₁) * g') := congrArg φ hg_eq
          _ = φ (Pi.mulSingle i₁ (g i₁)) * φ g' := map_mul φ _ _
          _ = φi i₁ (g i₁) := by rw [hrest1, mul_one]; rfl
      let α : S ≃* S := MulEquiv.ofBijective (φi i₁) ⟨hi₁_inj, hi₁_surj⟩
      have hrel : coordRel H i₁.1 t₀ :=
        ⟨α, fun h hh ↦ by
          have hfa : φ (fun i : T' ↦ h i.1) = h t₀ := hφ_apply h hh
          rw [hφ_eq_i₁] at hfa
          exact hfa.symm⟩
      have heq : i₁.1 = t₀ := hT i₁.1 (Finset.mem_insert_of_mem i₁.2) t₀
        (Finset.mem_insert_self t₀ T') hrel
      exact ht₀ (heq ▸ i₁.2)
    · intro f
      obtain ⟨h₁, hh₁, h1eq⟩ := hih (fun i : T' ↦ f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
      have hmem : (h₁ t₀)⁻¹ * f ⟨t₀, Finset.mem_insert_self t₀ T'⟩ ∈ K₀ :=
        htop.symm ▸ Subgroup.mem_top _
      obtain ⟨h₂, hh₂, h2t, h2T⟩ := hmem
      refine ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, fun ⟨i, hi⟩ ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with hit | hi'
      · subst hit
        change h₁ i * h₂ i = f ⟨i, Finset.mem_insert_self i T'⟩
        rw [h2t, mul_inv_cancel_left]
      · change h₁ i * h₂ i = f ⟨i, hi⟩
        rw [h2T i hi', mul_one]
        exact h1eq ⟨i, hi'⟩

/-- Closed Goursat–Fleischer representation: for a closed subgroup $H \le (I \to S)$ ($S$ finite
non-abelian simple) with surjective coordinate projections, let $\Omega = I / {\sim}$. Then there
exist automorphisms $\alpha_i : S \simeq^* S$ (linking $\mathrm{out}([i])$ to $i$) such that $H$
consists precisely of the functions $i \mapsto \alpha_i(f([i]))$ for arbitrary
$f : \Omega \to S$. -/
theorem goursat_fleischer_closed {I S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    [TopologicalSpace S]
    (hnonab : ¬ ∀ a b : S, a * b = b * a)
    (H : Subgroup (I → S)) (hH_closed : IsClosed (H : Set (I → S)))
    (hsurj : ∀ (i : I) (s : S), ∃ h ∈ H, h i = s) :
    let st : Setoid I := ⟨coordRel H, coordRel_equivalence H⟩
    ∃ (α : I → (S ≃* S)),
      (∀ (i : I) (h : I → S), h ∈ H → h i = α i (h (Quotient.out (Quotient.mk st i)))) ∧
      (∀ (f : Quotient st → S), (fun i : I ↦ α i (f (Quotient.mk st i))) ∈ H) ∧
      (∀ (ω : Quotient st) (s : S), α (Quotient.out ω) s = s) := by
  classical
  let st : Setoid I := ⟨coordRel H, coordRel_equivalence H⟩
  have hrel_out : ∀ i : I, coordRel H (Quotient.out (Quotient.mk st i)) i := fun i ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk st i))
  let α : I → (S ≃* S) := fun i ↦ (hrel_out i).choose
  have hα_apply : ∀ (i : I) (h : I → S), h ∈ H →
      h i = α i (h (Quotient.out (Quotient.mk st i))) := fun i h hh ↦
    (hrel_out i).choose_spec h hh
  have hα_out : ∀ (ω : Quotient st) (s : S), α (Quotient.out ω) s = s := by
    intro ω s
    obtain ⟨h, hh, hs⟩ := hsurj (Quotient.out ω) s
    have h1 := hα_apply (Quotient.out ω) h hh
    have hmk : Quotient.mk st (Quotient.out ω) = ω := Quotient.out_eq ω
    rw [hmk, hs] at h1
    exact h1.symm
  refine ⟨α, hα_apply, fun f ↦ ?_, hα_out⟩
  let x : I → S := fun i ↦ α i (f (Quotient.mk st i))
  change x ∈ (H : Set (I → S))
  rw [← hH_closed.closure_eq, mem_closure_iff_nhds]
  intro U hU
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨F, hF_fin, t, ht, hFt⟩ := hU
  let Ffin : Finset I := hF_fin.toFinset
  let T : Finset I := Ffin.image (fun i ↦ Quotient.out (Quotient.mk st i))
  have hT_ineq : ∀ i ∈ T, ∀ j ∈ T, coordRel H i j → i = j := by
    intro i hi j hj hrel
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
    have hq : Quotient.mk st (Quotient.out (Quotient.mk st a)) =
        Quotient.mk st (Quotient.out (Quotient.mk st b)) := Quotient.sound hrel
    rw [Quotient.out_eq, Quotient.out_eq] at hq
    rw [hq]
  obtain ⟨h, hhH, hhT⟩ := goursat_fleischer_finset hnonab H hsurj T hT_ineq
    (fun i : T ↦ f (Quotient.mk st i.1))
  refine ⟨h, hFt fun i hiF ↦ ?_, hhH⟩
  have hiF' : i ∈ Ffin := hF_fin.mem_toFinset.mpr hiF
  have ht_mem : Quotient.out (Quotient.mk st i) ∈ T :=
    Finset.mem_image.mpr ⟨i, hiF', rfl⟩
  have hhi : h i = x i := by
    rw [hα_apply i h hhH, hhT ⟨Quotient.out (Quotient.mk st i), ht_mem⟩, Quotient.out_eq]
  rw [hhi]
  exact mem_of_mem_nhds (ht i)

end GoursatFleischer

end PaperLib.Dynamics.Topological
