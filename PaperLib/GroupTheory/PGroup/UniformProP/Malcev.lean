module

public import PaperLib.GroupTheory.PGroup.UniformProP.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow

import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Separation.Connected
import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Graded.PadicModule

/-!
# Mal'cev–Lazard $\mathbb{Z}_p^d$-Coordinates on Uniform Pro-`p` Groups

This module develops the Mal'cev–Lazard coordinate theory for profinite uniform pro-`p` groups
under standard Lean axioms:

- The continuous ordered $p$-adic power map `PaperLib.IsProP.malcevMap`
  ($\Phi_a(\lambda) = a_0^{\lambda_0} a_1^{\lambda_1} \cdots a_{d-1}^{\lambda_{d-1}}$) on any
  profinite pro-$p$ group, together with its basic evaluation and congruence properties modulo
  $\lambda_n(G)$.
- The Mal'cev–Lazard coordinate congruence `PaperLib.IsUniformProP.mk_malcevMap_eq_iff`: for a lift
  $a \in G^d$ of a $\mathbb{Z}/p\mathbb{Z}$-basis of $\mathrm{gr}_0(G)$,
  $\Phi_a(\lambda) \equiv \Phi_a(\mu) \pmod{\lambda_n(G)}$ if and only if
  $p^n \mid \lambda_j - \mu_j$ for all $j$.
- The filtration characterization `PaperLib.IsUniformProP.malcevMap_mem_pLowerCentralSeries_iff`
  ($\Phi_a(\lambda) \in \lambda_k(G) \iff \forall j,\, p^k \mid \lambda_j$), bijectivity
  `PaperLib.IsUniformProP.bijective_malcevMap`, and the global coordinate homeomorphism
  `PaperLib.IsUniformProP.malcevHomeomorph : (Fin d → ℤ_[p]) ≃ₜ G`.

## Main declarations

- `PaperLib.IsProP.malcevMap`, `PaperLib.IsProP.continuous_malcevMap`,
  `PaperLib.IsProP.mk_malcevMap_eq_of_forall_pow_dvd_sub`: the continuous Mal'cev–Lazard ordered
  $p$-adic power map $\Phi_a : \mathbb{Z}_p^d \to G$.
- `PaperLib.IsUniformProP.mk_malcevMap_eq_iff`,
  `PaperLib.IsUniformProP.malcevMap_mem_pLowerCentralSeries_iff`,
  `PaperLib.IsUniformProP.bijective_malcevMap`, `PaperLib.IsUniformProP.malcevHomeomorph`,
  `PaperLib.IsUniformProP.malcevHomeomorph_apply`: Mal'cev–Lazard coordinate congruences,
  filtration characterization, and global $\mathbb{Z}_p^d$-homeomorphism.

## References

- J. D. Dixon, M. P. F. du Sautoy, A. Mann, and D. Segal, *Analytic Pro-p Groups*, 2nd ed.,
  Cambridge University Press, 1999.
- M. Lazard, *Groupes analytiques p-adiques*, Publ. Math. IHÉS 26 (1965), 389–603.
- A. Lubotzky and A. Mann, *Powerful p-groups. II. p-adic analytic groups*, J. Algebra 105
  (1987), 506–515.
-/

public section

namespace PaperLib

/-! ### Mal'cev–Lazard $\mathbb{Z}_p^d$-coordinates -/

namespace IsProP

open Subgroup TauCeti

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The **Mal'cev–Lazard coordinate map** $\Phi_a : \mathbb{Z}_p^d \to G$ associated with an
ordered tuple $a = (a_0, \dots, a_{d-1}) \in G^d$ in a profinite pro-$p$ group $G$:
$\Phi_a(\lambda) = a_0^{\lambda_0} a_1^{\lambda_1} \cdots a_{d-1}^{\lambda_{d-1}}$. -/
noncomputable def malcevMap (hG : IsProP p G) {d : ℕ} (a : Fin d → G)
    (lam : Fin d → ℤ_[p]) : G :=
  (List.ofFn fun j ↦ hG.padicPow (a j) (lam j)).prod

/-- Definitional equation for `PaperLib.IsProP.malcevMap`. -/
theorem malcevMap_def (hG : IsProP p G) {d : ℕ} (a : Fin d → G)
    (lam : Fin d → ℤ_[p]) :
    malcevMap hG a lam = (List.ofFn fun j ↦ hG.padicPow (a j) (lam j)).prod := by
  rfl

/-- In dimension $0$, `malcevMap` is identically $1$. -/
@[simp, grind =]
theorem malcevMap_zero_dim (hG : IsProP p G) (a : Fin 0 → G) (lam : Fin 0 → ℤ_[p]) :
    malcevMap hG a lam = 1 := by
  rw [malcevMap_def, List.ofFn_zero, List.prod_nil]

/-- Recursive expansion of `malcevMap` peeling off the $0$-th coordinate. -/
theorem malcevMap_succ (hG : IsProP p G) {d : ℕ} (a : Fin (d + 1) → G)
    (lam : Fin (d + 1) → ℤ_[p]) :
    malcevMap hG a lam =
      hG.padicPow (a 0) (lam 0) * malcevMap hG (Fin.tail a) (Fin.tail lam) := by
  rw [malcevMap_def, List.ofFn_succ, List.prod_cons, ← malcevMap_def]
  rfl

/-- At the zero tuple $0 \in \mathbb{Z}_p^d$, `malcevMap` evaluates to $1 \in G$. -/
@[simp, grind =]
theorem malcevMap_zero (hG : IsProP p G) {d : ℕ} (a : Fin d → G) :
    malcevMap hG a 0 = 1 := by
  induction d with
  | zero => exact malcevMap_zero_dim hG a 0
  | succ d ih =>
    have htail : Fin.tail (0 : Fin (d + 1) → ℤ_[p]) = 0 := rfl
    rw [malcevMap_succ, Pi.zero_apply, hG.padicPow_zero, one_mul, htail, ih]

/-- The Mal'cev–Lazard coordinate map $\Phi_a : \mathbb{Z}_p^d \to G$ is continuous. -/
theorem continuous_malcevMap (hG : IsProP p G) {d : ℕ} (a : Fin d → G) :
    Continuous (malcevMap hG a) := by
  induction d with
  | zero =>
    have hconst : malcevMap hG a = fun _ ↦ (1 : G) :=
      funext fun lam ↦ malcevMap_zero_dim hG a lam
    rw [hconst]
    exact continuous_const
  | succ d ih =>
    have hstep : malcevMap hG a = fun lam : Fin (d + 1) → ℤ_[p] ↦
        hG.padicPow (a 0) (lam 0) * malcevMap hG (Fin.tail a) (Fin.tail lam) :=
      funext (malcevMap_succ hG a)
    rw [hstep]
    have h0 : Continuous fun lam : Fin (d + 1) → ℤ_[p] ↦ hG.padicPow (a 0) (lam 0) :=
      (hG.continuous_padicPow.comp ((continuous_apply 0).prodMk continuous_const)).congr
        fun _ ↦ rfl
    have htail : Continuous (Fin.tail : (Fin (d + 1) → ℤ_[p]) → (Fin d → ℤ_[p])) :=
      continuous_pi fun i ↦ continuous_apply i.succ
    exact h0.mul ((ih (Fin.tail a)).comp htail)

/-- In any profinite pro-$p$ group, coordinatewise congruence $\lambda_j \equiv \mu_j \pmod{p^n}$
in $\mathbb{Z}_p$ implies $\Phi_a(\lambda) \equiv \Phi_a(\mu) \pmod{\lambda_n(G)}$. -/
theorem mk_malcevMap_eq_of_forall_pow_dvd_sub (hG : IsProP p G) {d : ℕ} (a : Fin d → G)
    {lam mu : Fin d → ℤ_[p]} {n : ℕ} (h : ∀ j : Fin d, (p : ℤ_[p]) ^ n ∣ lam j - mu j) :
    ((malcevMap hG a lam : G) : G ⧸ pLowerCentralSeries p G n) =
      ((malcevMap hG a mu : G) : G ⧸ _) := by
  rw [malcevMap_def, malcevMap_def, ← QuotientGroup.mk'_apply, ← QuotientGroup.mk'_apply,
    map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun j ↦ ?_))
  exact hG.mk_padicPow_eq_of_pow_dvd_sub (a j) n (h j)

end IsProP

namespace IsUniformProP

open Subgroup TauCeti

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Product of paired central factors in a monoid: if every $v_j$ commutes with all elements,
then $\prod_j (u_j v_j) = (\prod_j u_j) (\prod_j v_j)$. -/
private lemma list_ofFn_mul_prod_of_commute {M : Type*} [Monoid M] {d : ℕ} (u v : Fin d → M)
    (hv : ∀ (j : Fin d) (x : M), Commute x (v j)) :
    (List.ofFn fun j ↦ u j * v j).prod = (List.ofFn u).prod * (List.ofFn v).prod := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons]
    have htail : (fun i : Fin d ↦ u i.succ * v i.succ) = fun i ↦ Fin.tail u i * Fin.tail v i := rfl
    rw [htail, ih (Fin.tail u) (Fin.tail v) (fun i x ↦ hv i.succ x)]
    calc u 0 * v 0 * ((List.ofFn (Fin.tail u)).prod * (List.ofFn (Fin.tail v)).prod)
        = u 0 * (v 0 * (List.ofFn (Fin.tail u)).prod) * (List.ofFn (Fin.tail v)).prod := by
          simp only [mul_assoc]
      _ = u 0 * ((List.ofFn (Fin.tail u)).prod * v 0) * (List.ofFn (Fin.tail v)).prod := by
          rw [(hv 0 (List.ofFn (Fin.tail u)).prod).symm.eq]
      _ = u 0 * (List.ofFn (Fin.tail u)).prod * (v 0 * (List.ofFn (Fin.tail v)).prod) := by
          simp only [mul_assoc]

/-- **Mal'cev–Lazard coordinate congruence.** If $a \in G^d$ projects to a
$\mathbb{Z}/p\mathbb{Z}$-basis of $\mathrm{gr}_0(G)$ in a profinite uniform pro-$p$ group $G$,
then for all $\lambda, \mu \in \mathbb{Z}_p^d$ and every $n \in \mathbb{N}$,
$\Phi_a(\lambda) \equiv \Phi_a(\mu) \pmod{\lambda_n(G)}$ if and only if $p^n \mid \lambda_j - \mu_j$
in $\mathbb{Z}_p$ for every $j \in \mathrm{Fin}\, d$. -/
theorem mk_malcevMap_eq_iff (hG : IsUniformProP p G) {d : ℕ} (a : Fin d → G)
    (b : Module.Basis (Fin d) (ZMod p) (gradedPiece p G 0))
    (hb : ∀ j, gradedMkZero p G (a j) = b j) (lam mu : Fin d → ℤ_[p]) (n : ℕ) :
    ((IsProP.malcevMap hG.isProP a lam : G) : G ⧸ pLowerCentralSeries p G n) =
        ((IsProP.malcevMap hG.isProP a mu : G) : G ⧸ _) ↔
      ∀ j : Fin d, (p : ℤ_[p]) ^ n ∣ lam j - mu j := by
  refine ⟨?_, IsProP.mk_malcevMap_eq_of_forall_pow_dvd_sub hG.isProP a⟩
  induction n with
  | zero =>
    intro _ j
    rw [pow_zero]
    exact one_dvd _
  | succ n ih =>
    intro hcong
    have hcoarse :
        ((IsProP.malcevMap hG.isProP a lam : G) : G ⧸ pLowerCentralSeries p G n) =
          ((IsProP.malcevMap hG.isProP a mu : G) : G ⧸ _) := by
      simpa only [QuotientGroup.mapOfLE_mk] using
        congrArg (QuotientGroup.mapOfLE (pLowerCentralSeries_succ_le n)) hcong
    have hdvd_n := ih hcoarse
    choose c hc using hdvd_n
    let r : Fin d → ℕ := fun j ↦ (c j).appr 1
    let lam' : Fin d → ℤ_[p] := fun j ↦ mu j + ((p ^ n * r j : ℕ) : ℤ_[p])
    have happrox : ∀ j : Fin d, (p : ℤ_[p]) ^ (n + 1) ∣ lam j - lam' j := by
      intro j
      have hsub : lam j - lam' j = (p : ℤ_[p]) ^ n * (c j - (r j : ℤ_[p])) := by
        have hcj : lam j = mu j + (p : ℤ_[p]) ^ n * c j := eq_add_of_sub_eq' (hc j)
        rw [hcj]
        dsimp only [lam']
        push_cast
        ring
      rw [hsub, pow_succ]
      exact mul_dvd_mul_left _ (by simpa only [pow_one] using PadicInt.dvd_sub_appr (c j) 1)
    have hcong' :
        ((IsProP.malcevMap hG.isProP a lam' : G) : G ⧸ pLowerCentralSeries p G (n + 1)) =
          ((IsProP.malcevMap hG.isProP a mu : G) : G ⧸ _) :=
      (IsProP.mk_malcevMap_eq_of_forall_pow_dvd_sub hG.isProP a happrox).symm.trans hcong
    let w : Fin d → pLowerCentralSeries p G n := fun j ↦
      ⟨(a j) ^ p ^ n, by
        simpa using pow_pow_mem_pLowerCentralSeries (mem_pLowerCentralSeries_zero p (a j)) n⟩
    have hsplit :
        ((IsProP.malcevMap hG.isProP a lam' : G) : G ⧸ pLowerCentralSeries p G (n + 1)) =
          ((IsProP.malcevMap hG.isProP a mu : G) : G ⧸ _) *
            (((List.ofFn fun j ↦ w j ^ r j).prod : pLowerCentralSeries p G n) :
              G ⧸ pLowerCentralSeries p G (n + 1)) := by
      rw [IsProP.malcevMap_def, IsProP.malcevMap_def, ← QuotientGroup.mk'_apply,
        ← QuotientGroup.mk'_apply, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
      have hterm : (fun j : Fin d ↦
            QuotientGroup.mk' (pLowerCentralSeries p G (n + 1))
              (hG.isProP.padicPow (a j) (lam' j))) =
          fun j ↦ QuotientGroup.mk' (pLowerCentralSeries p G (n + 1))
              (hG.isProP.padicPow (a j) (mu j)) *
            ((((w j ^ r j : pLowerCentralSeries p G n) : G)) :
              G ⧸ pLowerCentralSeries p G (n + 1)) := by
        funext j
        dsimp only [lam']
        rw [hG.isProP.padicPow_add, hG.isProP.padicPow_natCast, pow_mul, map_mul]
        rfl
      simp only [Function.comp_def]
      rw [hterm, list_ofFn_mul_prod_of_commute _ _ fun j q ↦ ?_]
      · congr 1
        rw [SubmonoidClass.coe_list_prod, ← QuotientGroup.mk'_apply, map_list_prod,
          List.map_ofFn, List.map_ofFn]
        rfl
      · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        exact commute_mk_of_mem_pLowerCentralSeries (w j ^ r j).2 g
    have hprod_one :
        ((((List.ofFn fun j ↦ w j ^ r j).prod : pLowerCentralSeries p G n) : G) :
          G ⧸ pLowerCentralSeries p G (n + 1)) = 1 :=
      mul_left_cancel (hsplit.symm.trans (hcong'.trans (mul_one _).symm))
    have hgr_zero : gradedMk p G n (List.ofFn fun j ↦ w j ^ r j).prod = 0 :=
      gradedMk_eq_zero_iff.mpr ((QuotientGroup.eq_one_iff _).mp hprod_one)
    simp only [gradedMk_list_prod, List.map_ofFn, List.sum_ofFn, Function.comp_def] at hgr_zero
    have hsum_eq :
        (∑ j : Fin d, gradedMk p G n (w j ^ r j)) =
          hG.gradedPowIterLinearEquiv Fact.out n (∑ j : Fin d, (r j : ZMod p) • b j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [gradedMk_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), map_smul,
        hG.gradedPowIterLinearEquiv_apply, ← hb j, gradedPowIter_gradedMkZero]
    rw [hsum_eq, LinearEquiv.map_eq_zero_iff] at hgr_zero
    have hr_zero : ∀ j : Fin d, (r j : ZMod p) = 0 :=
      Fintype.linearIndependent_iff.mp b.linearIndependent (fun j ↦ (r j : ZMod p)) hgr_zero
    intro j
    have hc_dvd : (p : ℤ_[p]) ∣ c j := by
      rw [← PadicInt.toZMod_eq_zero_iff_dvd, ← PadicInt.cast_toZModPow_eq_toZMod one_ne_zero,
        PadicInt.toZModPow_eq_natCast_appr, ZMod.cast_natCast (dvd_pow_self p one_ne_zero)]
      exact hr_zero j
    rw [hc j, pow_succ]
    exact mul_dvd_mul_left _ hc_dvd

/-- **Mal'cev–Lazard filtration characterization.** Under the hypotheses of
`PaperLib.IsUniformProP.mk_malcevMap_eq_iff`, $\Phi_a(\lambda) \in \lambda_k(G)$ if and only if
$p^k \mid \lambda_j$ in $\mathbb{Z}_p$ for every $j \in \mathrm{Fin}\, d$. -/
theorem malcevMap_mem_pLowerCentralSeries_iff (hG : IsUniformProP p G) {d : ℕ}
    (a : Fin d → G) (b : Module.Basis (Fin d) (ZMod p) (gradedPiece p G 0))
    (hb : ∀ j, gradedMkZero p G (a j) = b j) (lam : Fin d → ℤ_[p]) (k : ℕ) :
    IsProP.malcevMap hG.isProP a lam ∈ pLowerCentralSeries p G k ↔
      ∀ j : Fin d, (p : ℤ_[p]) ^ k ∣ lam j := by
  have hiff := mk_malcevMap_eq_iff hG a b hb lam 0 k
  rw [IsProP.malcevMap_zero, QuotientGroup.mk_one, QuotientGroup.eq_one_iff] at hiff
  simpa only [Pi.zero_apply, sub_zero] using hiff

/-- A $p$-adic integer divisible by $p^n$ for every $n \in \mathbb{N}$ vanishes. -/
private lemma eq_zero_of_forall_pow_dvd {x : ℤ_[p]}
    (h : ∀ n : ℕ, (p : ℤ_[p]) ^ n ∣ x) : x = 0 := by
  by_contra hx
  have hv : x.valuation + 1 ≤ x.valuation :=
    (PadicInt.mem_span_pow_iff_le_valuation x hx (x.valuation + 1)).mp
      (Ideal.mem_span_singleton.mpr (h (x.valuation + 1)))
  omega

/-- For $a \in G^d$ projecting to a $\mathbb{Z}/p\mathbb{Z}$-basis of $\mathrm{gr}_0(G)$ in a
profinite uniform pro-$p$ group $G$, the Mal'cev–Lazard map $\Phi_a : \mathbb{Z}_p^d \to G$ is
bijective. -/
theorem bijective_malcevMap (hG : IsUniformProP p G) {d : ℕ} (a : Fin d → G)
    (b : Module.Basis (Fin d) (ZMod p) (gradedPiece p G 0))
    (hb : ∀ j, gradedMkZero p G (a j) = b j) :
    Function.Bijective (IsProP.malcevMap hG.isProP a) := by
  have hp : p.Prime := Fact.out
  have hd : uniformDimension p G = d := uniformDimension_eq_of_basis b
  refine ⟨fun lam mu heq ↦ ?_, fun g ↦ ?_⟩
  · funext j
    refine sub_eq_zero.mp (eq_zero_of_forall_pow_dvd fun n ↦ ?_)
    exact (mk_malcevMap_eq_iff hG a b hb lam mu n).mp (congrArg QuotientGroup.mk heq) j
  · have hsurj_level (n : ℕ) :
        ∃ lam : Fin d → ℤ_[p],
          ((IsProP.malcevMap hG.isProP a lam : G) : G ⧸ pLowerCentralSeries p G n) =
            (g : G ⧸ pLowerCentralSeries p G n) := by
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
      have : Finite (G ⧸ pLowerCentralSeries p G n) :=
        hG.isTopologicallyFinitelyGenerated.finite_quotient_pLowerCentralSeries hp n
      let F : (Fin d → ZMod (p ^ n)) → G ⧸ pLowerCentralSeries p G n := fun r ↦
        ((IsProP.malcevMap hG.isProP a fun j ↦ ((r j).val : ℤ_[p]) : G) :
          G ⧸ pLowerCentralSeries p G n)
      have hFinj : Function.Injective F := by
        intro r s hrs
        funext j
        have hdvd := (mk_malcevMap_eq_iff hG a b hb _ _ n).mp hrs j
        have hmod := (PadicInt.toZModPow_eq_iff_dvd_sub n).mpr hdvd
        simpa only [map_natCast, ZMod.natCast_zmod_val] using hmod.symm
      have hcard : Nat.card (Fin d → ZMod (p ^ n)) =
          Nat.card (G ⧸ pLowerCentralSeries p G n) := by
        rw [Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.card_zmod,
          ← pow_mul, hG.natCard_quotient_pLowerCentralSeries hp n, hd]
      let _ : Fintype (G ⧸ pLowerCentralSeries p G n) := Fintype.ofFinite _
      have hFsurj : Function.Surjective F :=
        ((Fintype.bijective_iff_injective_and_card F).mpr
          ⟨hFinj, by simpa only [Nat.card_eq_fintype_card] using hcard⟩).2
      obtain ⟨r, hr⟩ := hFsurj (g : G ⧸ _)
      exact ⟨fun j ↦ ((r j).val : ℤ_[p]), hr⟩
    let S : ℕ → Set (Fin d → ℤ_[p]) := fun n ↦
      {lam |
        ((IsProP.malcevMap hG.isProP a lam : G) : G ⧸ pLowerCentralSeries p G n) = (g : G ⧸ _)}
    have hSclosed (n : ℕ) : IsClosed (S n) :=
      isClosed_singleton.preimage
        (QuotientGroup.continuous_mk.comp (IsProP.continuous_malcevMap hG.isProP a))
    have hSanti (n : ℕ) : S (n + 1) ⊆ S n := fun lam hlam ↦
      show ((IsProP.malcevMap hG.isProP a lam : G) : G ⧸ pLowerCentralSeries p G n) =
          (g : G ⧸ _) from by
        simpa only [QuotientGroup.mapOfLE_mk] using
          congrArg (QuotientGroup.mapOfLE (pLowerCentralSeries_succ_le n)) hlam
    obtain ⟨lam, hlam⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
      hSanti hsurj_level (hSclosed 0).isCompact hSclosed
    refine ⟨lam, eq_of_forall_mk_eq_of_iInf_eq_bot (hG.iInf_pLowerCentralSeries_eq_bot hp)
      fun n ↦ Set.mem_iInter.mp hlam n⟩

/-- **Mal'cev–Lazard global coordinate homeomorphism.** For $a \in G^d$ projecting to a
$\mathbb{Z}/p\mathbb{Z}$-basis of $\mathrm{gr}_0(G)$ in a profinite uniform pro-$p$ group $G$,
$\Phi_a : \mathbb{Z}_p^d \xrightarrow{\sim} G$ is a homeomorphism. -/
noncomputable def malcevHomeomorph (hG : IsUniformProP p G) {d : ℕ}
    (a : Fin d → G) (b : Module.Basis (Fin d) (ZMod p) (gradedPiece p G 0))
    (hb : ∀ j, gradedMkZero p G (a j) = b j) :
    (Fin d → ℤ_[p]) ≃ₜ G :=
  let e : (Fin d → ℤ_[p]) ≃ G :=
    Equiv.ofBijective (IsProP.malcevMap hG.isProP a) (bijective_malcevMap hG a b hb)
  { e with
    continuous_toFun := IsProP.continuous_malcevMap hG.isProP a
    continuous_invFun :=
      (IsProP.continuous_malcevMap hG.isProP a).continuous_symm_of_equiv_compact_to_t2 (f := e) }

/-- Evaluation of `PaperLib.IsUniformProP.malcevHomeomorph` agrees with
`PaperLib.IsProP.malcevMap`. -/
@[simp, grind =]
theorem malcevHomeomorph_apply (hG : IsUniformProP p G) {d : ℕ}
    (a : Fin d → G) (b : Module.Basis (Fin d) (ZMod p) (gradedPiece p G 0))
    (hb : ∀ j, gradedMkZero p G (a j) = b j) (lam : Fin d → ℤ_[p]) :
    malcevHomeomorph hG a b hb lam = IsProP.malcevMap hG.isProP a lam := by
  rfl

end IsUniformProP

end PaperLib
