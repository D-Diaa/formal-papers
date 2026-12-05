module

public import PaperLib.GroupTheory.PGroup.MaximalClass

/-!
# Two-Step Centralizers and Exceptional Maximal-Class $p$-Groups

Following Blackburn (1958) and Leedham-Green--McKay, let $P$ be a maximal-class $p$-group of order
$p^n$ ($p$ prime, $n \ge 4$). In standard $1$-based indexing for the lower central series
($\gamma_1(P) = P$, $\gamma_2(P) = [P, P]$, and in general
$\gamma_{k+1}(P) = \mathrm{lowerCentralSeries}\;\top\;k$ in Mathlib's $0$-based convention), the
$2$-step centralizers of $P$ are the normal subgroups
\[
  C_P\bigl(\gamma_{k+1}(P) / \gamma_{k+3}(P)\bigr)
  = C_P\bigl(\mathrm{lowerCentralSeries}\;\top\;k /
      \mathrm{lowerCentralSeries}\;\top\;(k + 2)\bigr)
  \qquad (1 \le k \le n - 3),
\]
equivalently $C_P(\gamma_i(P) / \gamma_{i+2}(P))$ for $2 \le i = k + 1 \le n - 2$ (with $k = 1$,
i.e. $i = 2$, being Blackburn's chief centralizer $P_1$). A maximal-class $p$-group of order $p^n$
($n \ge 4$) is *exceptional* when it possesses more than one $2$-step centralizer.

We establish:
1. **Modular / section centralizers (`Subgroup.centralizerMod`)**: for $H, K \le G$ with
   $K \trianglelefteq G$, the preimage of $C_{G/K}(H K / K)$ in $G$, with membership
   equivalence $g \in C_G(H / K) \iff \forall h \in H,\; [g, h] \in K$, subgroup-inclusion
   equivalence $L \le C_G(H / K) \iff [L, H] \le K$, normality when $H \trianglelefteq G$,
   and transport under `MulEquiv`.
2. **Two-step centralizers in maximal-class $p$-groups**: `Group.lcsTwoStepCentralizer G k` and
   `IsMaximalClassPGroup.twoStepCentralizerSet G n` (together with its $1$-based indexing
   equivalence). For every maximal-class $p$-group $G$ of order $p^n$ ($p$ prime) and
   $1 \le k \le n - 3$, `Group.lcsTwoStepCentralizer G k` is a maximal normal subgroup of exact
   index $p$ and order $p^{n-1}$, containing $[G, G] = \Phi(G)$.
3. **Exceptional maximal-class $p$-groups (`PaperLib.IsExceptionalMaximalClassPGroup` and the
   legacy `IsExceptionalMaximalClassPGroup`)**: equivalence with the $1$-based definition and with
   $1 < |\mathrm{twoStepCentralizerSet}\;P\;n|$, `MulEquiv` invariance, projection to
   `IsMaximalClassPGroup`, and the sharpness bound $n \ge 5$ (no maximal-class group of order
   $p^3$ or $p^4$ is exceptional). `PaperLib.IsExceptionalMaximalClassPGroup` bundles `p.Prime` to
   exclude degenerate witnesses at `p = 0` or composite `p`.
4. **Dihedral negative family and order-$5^6$ positive witness**: for all $m \ge 2$, every
   $2$-step centralizer of `DihedralGroup (2 ^ m)` equals the rotation subgroup
   $\langle r \rangle$, so no dihedral $2$-group is exceptional; conversely, an explicit
   unitriangular-symplectic group of order $5^6$ has maximal class with distinct $2$-step
   centralizers at $k = 1$ and $k = 3$, proving `exists_isExceptionalMaximalClassPGroup_five`.

## Main declarations

* `Subgroup.centralizerMod`, `Subgroup.centralizerMod_def`, `Subgroup.mem_centralizerMod_iff`,
  `Subgroup.mem_centralizerMod_iff_conj`, `Subgroup.le_centralizerMod_iff`,
  `Subgroup.centralizerMod_bot`, `Subgroup.map_centralizerMod`: modular section centralizer API.
* `Group.lcsTwoStepCentralizer`, `Group.lcsTwoStepCentralizer_def`,
  `Group.mem_lcsTwoStepCentralizer_iff`, `Group.map_twoStepCentralizer`,
  `IsMaximalClassPGroup.twoStepCentralizerSet`, `IsMaximalClassPGroup.twoStepCentralizerSet_def`,
  `IsMaximalClassPGroup.mem_twoStepCentralizerSet_iff`,
  `IsMaximalClassPGroup.mem_twoStepCentralizerSet_iff_one_based`: $0$-based and $1$-based
  two-step centralizer API.
* `IsMaximalClassPGroup.index_twoStepCentralizer_eq_prime`,
  `IsMaximalClassPGroup.natCard_lcsTwoStepCentralizer`,
  `IsMaximalClassPGroup.isCoatom_twoStepCentralizer`,
  `IsMaximalClassPGroup.commutator_le_twoStepCentralizer`,
  `IsMaximalClassPGroup.frattini_le_twoStepCentralizer`: index-$p$ maximality of every two-step
  centralizer in a maximal-class $p$-group.
* `PaperLib.IsExceptionalMaximalClassPGroup`, `PaperLib.isExceptionalMaximalClassPGroup_iff`,
  `PaperLib.not_isExceptionalMaximalClassPGroup_of_not_prime`,
  `PaperLib.IsExceptionalMaximalClassPGroup.finite`,
  `PaperLib.IsExceptionalMaximalClassPGroup.five_le_of_natCard_eq_pow`: canonical prime-bundled
  predicate and projections for exceptional maximal-class $p$-groups.
* `IsExceptionalMaximalClassPGroup`, `isExceptionalMaximalClassPGroup_def`,
  `isExceptionalMaximalClassPGroup_iff`, `isExceptionalMaximalClassPGroup_iff_one_based`,
  `isExceptionalMaximalClassPGroup_iff_one_lt_ncard`,
  `IsExceptionalMaximalClassPGroup.of_mulEquiv`, `isExceptionalMaximalClassPGroup_congr`,
  `IsExceptionalMaximalClassPGroup.isMaximalClassPGroup`,
  `IsExceptionalMaximalClassPGroup.five_le_of_natCard_eq_pow`,
  `not_isExceptionalMaximalClassPGroup_of_natCard_eq_pow_four`: legacy predicate (omitting
  `p.Prime` for backward compatibility), transfer, and order sharpness.
* `twoStepCentralizer_dihedralGroup_two_pow`,
  `not_isExceptionalMaximalClassPGroup_two_dihedralGroup_two_pow`,
  `exists_isExceptionalMaximalClassPGroup_five`: negative dihedral family and positive
  order-$5^6$ witness.
-/

public section

open Subgroup
open scoped commutatorElement

/-! ### 1. Modular / Section Centralizer `Subgroup.centralizerMod` -/

namespace Subgroup

section CentralizerMod

variable {G : Type*} [Group G]

/-- Given subgroups $H, K \le G$ with $K \trianglelefteq G$, `centralizerMod H K` is the
modular (section) centralizer $C_G(H / K) = \{ g \in G \mid \forall h \in H,\; [g, h] \in K \}$,
defined as the preimage under $G \twoheadrightarrow G / K$ of the centralizer of $H K / K$ in
$G / K$. -/
@[expose] def centralizerMod (H K : Subgroup G) [K.Normal] : Subgroup G :=
  (centralizer ((H.map (QuotientGroup.mk' K)) : Set (G ⧸ K))).comap (QuotientGroup.mk' K)

/-- Unfolding equation for `Subgroup.centralizerMod`. -/
theorem centralizerMod_def (H K : Subgroup G) [K.Normal] :
    centralizerMod H K =
      (centralizer ((H.map (QuotientGroup.mk' K)) : Set (G ⧸ K))).comap (QuotientGroup.mk' K) :=
  rfl

/-- Commutator-form membership characterization for `Subgroup.centralizerMod`. -/
theorem mem_centralizerMod_iff {H K : Subgroup G} [K.Normal] {g : G} :
    g ∈ centralizerMod H K ↔ ∀ h ∈ H, ⁅g, h⁆ ∈ K := by
  simp only [centralizerMod, mem_comap, mem_centralizer_iff_commutator_eq_one', SetLike.mem_coe,
    mem_map, QuotientGroup.mk'_apply, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun h _ ↦ ?_
  change (QuotientGroup.mk' K) g * (QuotientGroup.mk' K) h *
      ((QuotientGroup.mk' K) g)⁻¹ * ((QuotientGroup.mk' K) h)⁻¹ = 1 ↔ ⁅g, h⁆ ∈ K
  rw [← commutatorElement_def, ← map_commutatorElement, ← MonoidHom.mem_ker,
    QuotientGroup.ker_mk']

/-- Conjugation-form membership characterization for `Subgroup.centralizerMod`. -/
theorem mem_centralizerMod_iff_conj {H K : Subgroup G} [K.Normal] {g : G} :
    g ∈ centralizerMod H K ↔ ∀ h ∈ H, g * h * g⁻¹ * h⁻¹ ∈ K := by
  simp only [mem_centralizerMod_iff, commutatorElement_def]

@[simp]
theorem le_centralizerMod_iff {L H K : Subgroup G} [K.Normal] :
    L ≤ centralizerMod H K ↔ ⁅L, H⁆ ≤ K := by
  rw [commutator_le]
  exact ⟨fun hL g hg h hh ↦ mem_centralizerMod_iff.mp (hL hg) h hh,
    fun hcomm g hg ↦ mem_centralizerMod_iff.mpr fun h hh ↦ hcomm g hg h hh⟩

/-- `Subgroup.centralizerMod` is antitone in its left (centralized) subgroup argument. -/
theorem centralizerMod_antitone_left {H₁ H₂ K : Subgroup G} [K.Normal] (h : H₁ ≤ H₂) :
    centralizerMod H₂ K ≤ centralizerMod H₁ K :=
  fun _ hg ↦ mem_centralizerMod_iff.mpr fun x hx ↦ mem_centralizerMod_iff.mp hg x (h hx)

/-- `Subgroup.centralizerMod` is monotone in its right (modulus) normal subgroup argument. -/
theorem centralizerMod_mono_right {H K₁ K₂ : Subgroup G} [K₁.Normal] [K₂.Normal] (h : K₁ ≤ K₂) :
    centralizerMod H K₁ ≤ centralizerMod H K₂ :=
  fun _ hg ↦ mem_centralizerMod_iff.mpr fun x hx ↦ h (mem_centralizerMod_iff.mp hg x hx)

@[simp]
theorem centralizerMod_bot (H : Subgroup G) :
    centralizerMod H (⊥ : Subgroup G) = centralizer (H : Set G) := by
  ext g
  simp [mem_centralizerMod_iff, mem_centralizer_iff_commutator_eq_one']

/-- If both $H$ and $K$ are normal in $G$, then `Subgroup.centralizerMod H K` is normal in $G$. -/
instance instNormalCentralizerMod {H K : Subgroup G} [H.Normal] [K.Normal] :
    (centralizerMod H K).Normal := by
  have : (H.map (QuotientGroup.mk' K)).Normal :=
    Normal.map ‹_› (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
  exact Normal.comap inferInstance (QuotientGroup.mk' K)

/-- Transport of `Subgroup.centralizerMod` along a multiplicative group equivalence. -/
theorem map_centralizerMod {G' : Type*} [Group G'] (H K : Subgroup G) [K.Normal]
    (e : G ≃* G') [(K.map e.toMonoidHom).Normal] :
    (centralizerMod H K).map e.toMonoidHom =
      centralizerMod (H.map e.toMonoidHom) (K.map e.toMonoidHom) := by
  ext x
  simp only [mem_map, MulEquiv.coe_toMonoidHom, mem_centralizerMod_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩ y ⟨h, hh, rfl⟩
    rw [← map_commutatorElement]
    exact ⟨⁅g, h⁆, hg h hh, rfl⟩
  · intro hx
    refine ⟨e.symm x, fun h hh ↦ ?_, e.apply_symm_apply x⟩
    obtain ⟨k, hk, hkeq⟩ := hx (e h) ⟨h, hh, rfl⟩
    have hEq : ⁅e.symm x, h⁆ = k := by
      apply e.injective
      rw [map_commutatorElement, e.apply_symm_apply, ← hkeq]
    exact hEq ▸ hk

end CentralizerMod

end Subgroup

/-! ### 2. Two-Step Centralizers and Maximal-Class Index Theorem -/

namespace Group

/-- In $0$-based indexing for Mathlib's `lowerCentralSeries (⊤ : Subgroup G) k`, the $k$-th
two-step centralizer of $G$ is
`C_G(lowerCentralSeries ⊤ k / lowerCentralSeries ⊤ (k + 2))`. For $1 \le k \le n - 3$ in a
maximal-class $p$-group of order $p^n$, this corresponds to $C_G(\gamma_i(G) / \gamma_{i+2}(G))$
with $i = k + 1 \in \{2, \dots, n - 2\}$ in standard $1$-based indexing. -/
@[expose] def lcsTwoStepCentralizer (G : Type*) [Group G] (k : ℕ) : Subgroup G :=
  Subgroup.centralizerMod (lowerCentralSeries (⊤ : Subgroup G) k)
    (lowerCentralSeries (⊤ : Subgroup G) (k + 2))

/-- Unfolding equation for `Group.lcsTwoStepCentralizer`. -/
theorem lcsTwoStepCentralizer_def (G : Type*) [Group G] (k : ℕ) :
    lcsTwoStepCentralizer G k =
      Subgroup.centralizerMod (lowerCentralSeries (⊤ : Subgroup G) k)
        (lowerCentralSeries (⊤ : Subgroup G) (k + 2)) :=
  rfl

/-- Commutator-form membership characterization for `Group.lcsTwoStepCentralizer`. -/
theorem mem_lcsTwoStepCentralizer_iff {G : Type*} [Group G] {k : ℕ} {g : G} :
    g ∈ lcsTwoStepCentralizer G k ↔
      ∀ h ∈ lowerCentralSeries (⊤ : Subgroup G) k,
        ⁅g, h⁆ ∈ lowerCentralSeries (⊤ : Subgroup G) (k + 2) :=
  Subgroup.mem_centralizerMod_iff

/-- Every two-step centralizer `Group.lcsTwoStepCentralizer G k` is a normal subgroup of $G$. -/
instance instNormalTwoStepCentralizer (G : Type*) [Group G] (k : ℕ) :
    (lcsTwoStepCentralizer G k).Normal :=
  Subgroup.instNormalCentralizerMod

/-- Transport of `Group.lcsTwoStepCentralizer` along a multiplicative group equivalence. -/
theorem map_twoStepCentralizer {G H : Type*} [Group G] [Group H] (e : G ≃* H) (k : ℕ) :
    (lcsTwoStepCentralizer G k).map e.toMonoidHom = lcsTwoStepCentralizer H k := by
  have hmap : ∀ m : ℕ,
      (lowerCentralSeries (⊤ : Subgroup G) m).map e.toMonoidHom =
        lowerCentralSeries (⊤ : Subgroup H) m := fun m ↦ by
    rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective _ e.surjective]
  have : ((lowerCentralSeries (⊤ : Subgroup G) (k + 2)).map e.toMonoidHom).Normal :=
    Subgroup.Normal.map inferInstance e.toMonoidHom e.surjective
  rw [lcsTwoStepCentralizer_def, Subgroup.map_centralizerMod]
  ext x
  simp only [Subgroup.mem_centralizerMod_iff, mem_lcsTwoStepCentralizer_iff, hmap]

end Group

namespace IsMaximalClassPGroup

/-- The set of two-step centralizers of a group $G$ of nominal order $p^n$ ($n \ge 4$):
`{ C | ∃ k, 1 ≤ k ∧ k ≤ n - 3 ∧ Group.lcsTwoStepCentralizer G k = C }`. -/
@[expose] def twoStepCentralizerSet (G : Type*) [Group G] (n : ℕ) : Set (Subgroup G) :=
  Group.lcsTwoStepCentralizer G '' Set.Icc 1 (n - 3)

/-- Unfolding equation for `IsMaximalClassPGroup.twoStepCentralizerSet`. -/
theorem twoStepCentralizerSet_def (G : Type*) [Group G] (n : ℕ) :
    twoStepCentralizerSet G n = Group.lcsTwoStepCentralizer G '' Set.Icc 1 (n - 3) :=
  rfl

/-- Membership characterization for `IsMaximalClassPGroup.twoStepCentralizerSet`. -/
theorem mem_twoStepCentralizerSet_iff {G : Type*} [Group G] {n : ℕ} {C : Subgroup G} :
    C ∈ twoStepCentralizerSet G n ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 3 ∧ Group.lcsTwoStepCentralizer G k = C := by
  simp only [twoStepCentralizerSet, Set.mem_image, Set.mem_Icc, and_assoc]

/-- $1$-based indexing characterization of `IsMaximalClassPGroup.twoStepCentralizerSet`:
$C \in \mathrm{twoStepCentralizerSet}(G, n)$ iff $C = C_G(\gamma_i(G) / \gamma_{i+2}(G))$ for
some $2 \le i \le n - 2$, where $\gamma_i(G) = \mathrm{lowerCentralSeries}\;\top\;(i - 1)$. -/
theorem mem_twoStepCentralizerSet_iff_one_based {G : Type*} [Group G] {n : ℕ}
    {C : Subgroup G} :
    C ∈ twoStepCentralizerSet G n ↔
      ∃ i : ℕ, 2 ≤ i ∧ i ≤ n - 2 ∧
        Subgroup.centralizerMod (lowerCentralSeries (⊤ : Subgroup G) (i - 1))
          (lowerCentralSeries (⊤ : Subgroup G) (i + 1)) = C := by
  simp only [mem_twoStepCentralizerSet_iff]
  by_cases hn : 4 ≤ n
  · constructor
    · rintro ⟨k, hk1, hkn, rfl⟩
      refine ⟨k + 1, by omega, by omega, ?_⟩
      rw [Group.lcsTwoStepCentralizer_def, Nat.add_sub_cancel, add_assoc]
    · rintro ⟨i, hi2, hin, rfl⟩
      refine ⟨i - 1, by omega, by omega, ?_⟩
      rw [Group.lcsTwoStepCentralizer_def, show i - 1 + 2 = i + 1 by omega]
  · constructor
    · rintro ⟨k, hk1, hkn, -⟩; omega
    · rintro ⟨i, hi2, hin, -⟩; omega

section IndexTheorem

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- In a maximal-class $p$-group $G$ of order $p^n$ ($p$ prime) with $1 \le k \le n - 3$, the
$k$-th two-step centralizer `Group.lcsTwoStepCentralizer G k` has exact index $p$ in $G$. -/
theorem index_twoStepCentralizer_eq_prime (hG : IsMaximalClassPGroup p G) {n k : ℕ}
    (hcard : Nat.card G = p ^ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 3) :
    (Group.lcsTwoStepCentralizer G k).index = p := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  have hn : 4 ≤ n := by omega
  let A : Subgroup G := lowerCentralSeries (⊤ : Subgroup G) k
  let M : Subgroup G := lowerCentralSeries (⊤ : Subgroup G) (k + 1)
  let B : Subgroup G := lowerCentralSeries (⊤ : Subgroup G) (k + 2)
  have hB_le_M : B ≤ M := Subgroup.lowerCentralSeries_antitone ⊤ (Nat.le_succ (k + 1))
  have hM_le_A : M ≤ A := Subgroup.lowerCentralSeries_antitone ⊤ (Nat.le_succ k)
  have hcardA : Nat.card ↥A = p ^ (n - 1 - k) :=
    hG.natCard_lowerCentralSeries hcard hk1 (by omega)
  have hcardM : Nat.card ↥M = p ^ (n - 2 - k) := by
    rw [show M = lowerCentralSeries (⊤ : Subgroup G) (k + 1) from rfl,
      hG.natCard_lowerCentralSeries hcard (by omega : 1 ≤ k + 1) (by omega),
      show n - 1 - (k + 1) = n - 2 - k by omega]
  have hcardB : Nat.card ↥B = p ^ (n - 3 - k) := by
    rw [show B = lowerCentralSeries (⊤ : Subgroup G) (k + 2) from rfl,
      hG.natCard_lowerCentralSeries hcard (by omega : 1 ≤ k + 2) (by omega),
      show n - 1 - (k + 2) = n - 3 - k by omega]
  let π : G →* G ⧸ B := QuotientGroup.mk' B
  let Z₀ : Subgroup (G ⧸ B) := M.map π
  have hZ₀_central : Z₀ ≤ Subgroup.center (G ⧸ B) := by
    rintro q ⟨m, hm, rfl⟩
    refine Subgroup.mem_center_iff.mpr fun x ↦ ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective B x
    have hcomm : ⁅g, m⁆ ∈ B := by
      have hmem : ⁅m, g⁆ ∈ B := by
        change ⁅m, g⁆ ∈ ⁅M, (⊤ : Subgroup G)⁆
        exact Subgroup.commutator_mem_commutator hm (Subgroup.mem_top g)
      simpa [commutatorElement_inv] using B.inv_mem hmem
    have hq : π ⁅g, m⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hcomm
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at hq
    exact hq
  have hcardZ₀ : Nat.card ↥Z₀ = p := by
    let φM : M →* G ⧸ B := π.comp M.subtype
    have hkerM : φM.ker = B.subgroupOf M := by
      ext ⟨m, hm⟩
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
      exact QuotientGroup.eq_one_iff m
    have hrangeM : φM.range = Z₀ := by
      ext q
      simp [φM, Z₀, π]
    have hquo := Nat.card_congr (QuotientGroup.quotientKerEquivRange φM).toEquiv
    rw [hrangeM, hkerM] at hquo
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (B.subgroupOf M)
    have hcard_sub : Nat.card ↥(B.subgroupOf M) = Nat.card ↥B := by
      refine Nat.card_congr (Equiv.ofBijective
        (fun x ↦ (⟨x.1.1, x.2⟩ : ↥B))
        ⟨fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun u : ↥B ↦ u.1) h)),
          fun ⟨b, hb⟩ ↦ ⟨⟨⟨b, hB_le_M hb⟩, hb⟩, rfl⟩⟩)
    rw [hquo, hcard_sub, hcardM, hcardB,
      show n - 2 - k = (n - 3 - k) + 1 by omega, pow_succ'] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hmul.symm
  have hcardAM : Nat.card (A ⧸ M.subgroupOf A) = p := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (M.subgroupOf A)
    have hcard_sub : Nat.card ↥(M.subgroupOf A) = Nat.card ↥M := by
      refine Nat.card_congr (Equiv.ofBijective
        (fun x ↦ (⟨x.1.1, x.2⟩ : ↥M))
        ⟨fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun u : ↥M ↦ u.1) h)),
          fun ⟨m, hm⟩ ↦ ⟨⟨⟨m, hM_le_A hm⟩, hm⟩, rfl⟩⟩)
    rw [hcard_sub, hcardA, hcardM,
      show n - 1 - k = (n - 2 - k) + 1 by omega, pow_succ'] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hmul.symm
  have hcyc : IsCyclic (A ⧸ M.subgroupOf A) := isCyclic_of_prime_card hcardAM
  obtain ⟨q₀, hq₀⟩ := IsCyclic.exists_generator (α := A ⧸ M.subgroupOf A)
  obtain ⟨⟨a₀, ha₀⟩, rfl⟩ := QuotientGroup.mk_surjective q₀
  have ha₀_gen : ∀ a ∈ A, ∃ r : ℤ, ∃ m ∈ M, a = a₀ ^ r * m := by
    intro a ha
    have hmem : QuotientGroup.mk (s := M.subgroupOf A) ⟨a, ha⟩ ∈
        Subgroup.zpowers (QuotientGroup.mk (s := M.subgroupOf A) ⟨a₀, ha₀⟩) :=
      hq₀ _
    obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hmem
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq] at hr
    refine ⟨r, (a₀ ^ r)⁻¹ * a, hr, by group⟩
  have hcomm_mem_Z₀ : ∀ g : G, π ⁅g, a₀⁆ ∈ Z₀ := fun g ↦ by
    have hmem : ⁅g, a₀⁆ ∈ M := by
      have hmem' : ⁅a₀, g⁆ ∈ M := by
        change ⁅a₀, g⁆ ∈ ⁅A, (⊤ : Subgroup G)⁆
        exact Subgroup.commutator_mem_commutator ha₀ (Subgroup.mem_top g)
      simpa [commutatorElement_inv] using M.inv_mem hmem'
    exact Subgroup.mem_map.mpr ⟨⁅g, a₀⁆, hmem, rfl⟩
  let φ : G →* Z₀ :=
    { toFun := fun g ↦ ⟨π ⁅g, a₀⁆, hcomm_mem_Z₀ g⟩
      map_one' := by ext; simp [π]
      map_mul' := fun g₁ g₂ ↦ by
        ext
        simp only [Subgroup.coe_mul, commutatorElement_mul_left_eq_conj_mul, map_mul, map_inv]
        have hz2 : π ⁅g₂, a₀⁆ ∈ Subgroup.center (G ⧸ B) := hZ₀_central (hcomm_mem_Z₀ g₂)
        have hz1 : π ⁅g₁, a₀⁆ ∈ Subgroup.center (G ⧸ B) := hZ₀_central (hcomm_mem_Z₀ g₁)
        rw [mul_assoc (π g₁), (Subgroup.mem_center_iff.mp hz2 (π g₁)⁻¹).symm,
          ← mul_assoc (π g₁), mul_inv_cancel, one_mul]
        exact Subgroup.mem_center_iff.mp hz1 (π ⁅g₂, a₀⁆) }
  have hker_eq : φ.ker = Group.lcsTwoStepCentralizer G k := by
    ext g
    simp only [MonoidHom.mem_ker, Subtype.ext_iff, OneMemClass.coe_one, φ,
      Group.mem_lcsTwoStepCentralizer_iff]
    constructor
    · intro hg a ha
      obtain ⟨r, m, hm, rfl⟩ := ha₀_gen a ha
      have hcomm_a₀ : Commute (π g) (π a₀) := by
        rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
        exact hg
      have hcomm_m : Commute (π g) (π m) :=
        Subgroup.mem_center_iff.mp
          (hZ₀_central (Subgroup.mem_map.mpr ⟨m, hm, rfl⟩)) (π g)
      have hcomm_a : Commute (π g) (π (a₀ ^ r * m)) := by
        rw [map_mul, map_zpow]
        exact (hcomm_a₀.zpow_right r).mul_right hcomm_m
      rw [← QuotientGroup.eq_one_iff]
      change π ⁅g, a₀ ^ r * m⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact hcomm_a
    · intro hg
      have hB : ⁅g, a₀⁆ ∈ B := hg a₀ ha₀
      exact (QuotientGroup.eq_one_iff _).mpr hB
  have hrange_ne : φ.range ≠ ⊥ := by
    intro hbot
    have hker_top : φ.ker = ⊤ := MonoidHom.ker_eq_top_iff.mpr (MonoidHom.range_eq_bot_iff.mp hbot)
    rw [hker_eq] at hker_top
    have hM_le_B : M ≤ B := by
      change ⁅A, (⊤ : Subgroup G)⁆ ≤ B
      rw [Subgroup.commutator_comm]
      exact Subgroup.le_centralizerMod_iff.mp (le_of_eq hker_top.symm)
    have hcard_le := Subgroup.card_le_of_le hM_le_B
    rw [hcardM, hcardB] at hcard_le
    have hpow_le := (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard_le
    omega
  have hcard_range : Nat.card ↥φ.range = p := by
    have hd := Subgroup.card_dvd_of_le (le_top : φ.range ≤ ⊤)
    rw [Subgroup.card_top, hcardZ₀] at hd
    exact (hp.eq_one_or_self_of_dvd _ hd).resolve_left fun h1 ↦
      hrange_ne (Subgroup.eq_bot_of_card_eq _ h1)
  have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  rw [← Subgroup.index_eq_card, hker_eq] at heq
  exact heq.trans hcard_range

/-- In a maximal-class $p$-group $G$ of order $p^n$ ($p$ prime) with $1 \le k \le n - 3$, the
$k$-th two-step centralizer `Group.lcsTwoStepCentralizer G k` has exact order $p^{n-1}$. -/
theorem natCard_lcsTwoStepCentralizer (hG : IsMaximalClassPGroup p G) {n k : ℕ}
    (hcard : Nat.card G = p ^ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 3) :
    Nat.card ↥(Group.lcsTwoStepCentralizer G k) = p ^ (n - 1) := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  have hn : 4 ≤ n := by omega
  have hmul := (Group.lcsTwoStepCentralizer G k).card_mul_index
  rw [hG.index_twoStepCentralizer_eq_prime hcard hk1 hkn, hcard,
    show p ^ n = p ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel (by omega)]] at hmul
  exact Nat.eq_of_mul_eq_mul_right hp.pos hmul

/-- Every two-step centralizer `Group.lcsTwoStepCentralizer G k` ($1 \le k \le n - 3$) in a
maximal-class $p$-group $G$ of order $p^n$ ($p$ prime) is a maximal proper subgroup (`IsCoatom`). -/
theorem isCoatom_twoStepCentralizer (hG : IsMaximalClassPGroup p G) {n k : ℕ}
    (hcard : Nat.card G = p ^ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 3) :
    IsCoatom (Group.lcsTwoStepCentralizer G k) :=
  Subgroup.isCoatom_of_index_prime
    (by rw [hG.index_twoStepCentralizer_eq_prime hcard hk1 hkn]; exact Fact.out)

/-- Every two-step centralizer `Group.lcsTwoStepCentralizer G k` ($1 \le k \le n - 3$) in a
maximal-class $p$-group $G$ of order $p^n$ ($p$ prime) contains the commutator subgroup $[G, G]$. -/
theorem commutator_le_twoStepCentralizer (hG : IsMaximalClassPGroup p G) {n k : ℕ}
    (hcard : Nat.card G = p ^ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 3) :
    commutator G ≤ Group.lcsTwoStepCentralizer G k := by
  have hcyc : IsCyclic (G ⧸ Group.lcsTwoStepCentralizer G k) :=
    isCyclic_of_prime_card (p := p)
      (by rw [← Subgroup.index_eq_card, hG.index_twoStepCentralizer_eq_prime hcard hk1 hkn])
  have : CommGroup (G ⧸ Group.lcsTwoStepCentralizer G k) := hcyc.commGroup
  have hle := Group.Abelianization.commutator_le_ker
    (QuotientGroup.mk' (Group.lcsTwoStepCentralizer G k))
  rwa [QuotientGroup.ker_mk'] at hle

/-- Every two-step centralizer `Group.lcsTwoStepCentralizer G k` ($1 \le k \le n - 3$) in a
maximal-class $p$-group $G$ of order $p^n$ ($p$ prime) contains the Frattini subgroup
$\Phi(G)$. -/
theorem frattini_le_twoStepCentralizer (hG : IsMaximalClassPGroup p G) {n k : ℕ}
    (hcard : Nat.card G = p ^ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 3) :
    frattini G ≤ Group.lcsTwoStepCentralizer G k :=
  hG.frattini_eq_commutator ▸ hG.commutator_le_twoStepCentralizer hcard hk1 hkn

end IndexTheorem

end IsMaximalClassPGroup

/-! ### 3. Exceptional Maximal-Class $p$-Groups -/

section Exceptional

/-- Legacy predicate for an **exceptional maximal-class $p$-group**
(`IsExceptionalMaximalClassPGroup p P`): there exists $n \ge 4$ with $|P| = p^n$,
$\mathrm{cl}(P) = n - 1$, and at least two distinct two-step centralizers
$C_P(\gamma_{k+1}(P) / \gamma_{k+3}(P))$ for $1 \le k \le n - 3$ (equivalently
$C_P(\gamma_i(P) / \gamma_{i+2}(P))$ for $2 \le i \le n - 2$ in standard $1$-based indexing).

For backward compatibility with downstream modules, this predicate does not bundle `p.Prime`;
callers should pair it with `[Fact p.Prime]` or use the canonical strengthened predicate
`PaperLib.IsExceptionalMaximalClassPGroup`, which requires `p.Prime` and excludes degenerate
witnesses at `p = 0` or composite `p`. -/
@[expose] def IsExceptionalMaximalClassPGroup (p : ℕ) (P : Type*) [Group P] : Prop :=
  ∃ n : ℕ, 4 ≤ n ∧ Nat.card P = p ^ n ∧ Group.nilpotencyClass P = n - 1 ∧
    ∃ k₁ k₂ : ℕ, 1 ≤ k₁ ∧ k₁ ≤ n - 3 ∧ 1 ≤ k₂ ∧ k₂ ≤ n - 3 ∧
      Group.lcsTwoStepCentralizer P k₁ ≠ Group.lcsTwoStepCentralizer P k₂

/-- Unfolding equation for `IsExceptionalMaximalClassPGroup`. -/
theorem isExceptionalMaximalClassPGroup_def (p : ℕ) (P : Type*) [Group P] :
    IsExceptionalMaximalClassPGroup p P =
      (∃ n : ℕ, 4 ≤ n ∧ Nat.card P = p ^ n ∧ Group.nilpotencyClass P = n - 1 ∧
        ∃ k₁ k₂ : ℕ, 1 ≤ k₁ ∧ k₁ ≤ n - 3 ∧ 1 ≤ k₂ ∧ k₂ ≤ n - 3 ∧
          Group.lcsTwoStepCentralizer P k₁ ≠ Group.lcsTwoStepCentralizer P k₂) :=
  rfl

/-- Unfolding equivalence for `IsExceptionalMaximalClassPGroup`. -/
theorem isExceptionalMaximalClassPGroup_iff {p : ℕ} {P : Type*} [Group P] :
    IsExceptionalMaximalClassPGroup p P ↔
      ∃ n : ℕ, 4 ≤ n ∧ Nat.card P = p ^ n ∧ Group.nilpotencyClass P = n - 1 ∧
        ∃ k₁ k₂ : ℕ, 1 ≤ k₁ ∧ k₁ ≤ n - 3 ∧ 1 ≤ k₂ ∧ k₂ ≤ n - 3 ∧
          Group.lcsTwoStepCentralizer P k₁ ≠ Group.lcsTwoStepCentralizer P k₂ :=
  Iff.rfl

/-- $1$-based indexing characterization of `IsExceptionalMaximalClassPGroup p P`:
$C_P(\gamma_{i_1}(P)/\gamma_{i_1+2}(P)) \neq C_P(\gamma_{i_2}(P)/\gamma_{i_2+2}(P))$ for some
$2 \le i_1, i_2 \le n - 2$. -/
theorem isExceptionalMaximalClassPGroup_iff_one_based {p : ℕ} {P : Type*} [Group P] :
    IsExceptionalMaximalClassPGroup p P ↔
      ∃ n : ℕ, 4 ≤ n ∧ Nat.card P = p ^ n ∧ Group.nilpotencyClass P = n - 1 ∧
        ∃ i₁ i₂ : ℕ, 2 ≤ i₁ ∧ i₁ ≤ n - 2 ∧ 2 ≤ i₂ ∧ i₂ ≤ n - 2 ∧
          Subgroup.centralizerMod (lowerCentralSeries (⊤ : Subgroup P) (i₁ - 1))
            (lowerCentralSeries (⊤ : Subgroup P) (i₁ + 1)) ≠
          Subgroup.centralizerMod (lowerCentralSeries (⊤ : Subgroup P) (i₂ - 1))
            (lowerCentralSeries (⊤ : Subgroup P) (i₂ + 1)) := by
  rw [isExceptionalMaximalClassPGroup_iff]
  refine exists_congr fun n ↦ and_congr_right fun hn ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨k₁, k₂, hk11, hk1n, hk21, hk2n, hne⟩
    refine ⟨k₁ + 1, k₂ + 1, by omega, by omega, by omega, by omega, ?_⟩
    simpa [Group.lcsTwoStepCentralizer_def, add_assoc] using hne
  · rintro ⟨i₁, i₂, hi12, hi1n, hi22, hi2n, hne⟩
    refine ⟨i₁ - 1, i₂ - 1, by omega, by omega, by omega, by omega, ?_⟩
    rw [Group.lcsTwoStepCentralizer_def, Group.lcsTwoStepCentralizer_def,
      show i₁ - 1 + 2 = i₁ + 1 by omega, show i₂ - 1 + 2 = i₂ + 1 by omega]
    exact hne

/-- Set-cardinality characterization of `IsExceptionalMaximalClassPGroup`: there exists
$n \ge 4$ with $|P| = p^n$, $\mathrm{cl}(P) = n - 1$, and
$1 < |\mathrm{twoStepCentralizerSet}\;P\;n|$. -/
theorem isExceptionalMaximalClassPGroup_iff_one_lt_ncard {p : ℕ} {P : Type*} [Group P] :
    IsExceptionalMaximalClassPGroup p P ↔
      ∃ n : ℕ, 4 ≤ n ∧ Nat.card P = p ^ n ∧ Group.nilpotencyClass P = n - 1 ∧
        1 < (IsMaximalClassPGroup.twoStepCentralizerSet P n).ncard := by
  rw [isExceptionalMaximalClassPGroup_iff]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  have hfin : (IsMaximalClassPGroup.twoStepCentralizerSet P n).Finite :=
    (Set.finite_Icc 1 (n - 3)).image (Group.lcsTwoStepCentralizer P)
  rw [Set.one_lt_ncard_iff hfin]
  simp only [IsMaximalClassPGroup.mem_twoStepCentralizerSet_iff]
  constructor
  · rintro ⟨k₁, k₂, hk11, hk1n, hk21, hk2n, hne⟩
    exact ⟨Group.lcsTwoStepCentralizer P k₁, Group.lcsTwoStepCentralizer P k₂,
      ⟨k₁, hk11, hk1n, rfl⟩, ⟨k₂, hk21, hk2n, rfl⟩, hne⟩
  · rintro ⟨C₁, C₂, ⟨k₁, hk11, hk1n, rfl⟩, ⟨k₂, hk21, hk2n, rfl⟩, hne⟩
    exact ⟨k₁, k₂, hk11, hk1n, hk21, hk2n, hne⟩

/-- Exceptional maximal class transfers along multiplicative group equivalences. -/
theorem IsExceptionalMaximalClassPGroup.of_mulEquiv {p : ℕ} {P Q : Type*} [Group P] [Group Q]
    (hP : IsExceptionalMaximalClassPGroup p P) (e : P ≃* Q) :
    IsExceptionalMaximalClassPGroup p Q := by
  obtain ⟨n, hn, hcard, hcl, k₁, k₂, hk11, hk1n, hk21, hk2n, hne⟩ := hP
  have hmaxP : IsMaximalClassPGroup p P := isMaximalClassPGroup_iff.mpr ⟨n, by omega, hcard, hcl⟩
  have hnilP : Group.IsNilpotent P := hmaxP.isNilpotent
  have : Group.IsNilpotent Q := Group.nilpotent_of_mulEquiv e
  have hcardQ : Nat.card Q = p ^ n := (Nat.card_congr e.toEquiv.symm).trans hcard
  have hclQ : Group.nilpotencyClass Q = n - 1 := by
    have h1 : Group.nilpotencyClass Q ≤ Group.nilpotencyClass P :=
      Group.nilpotencyClass_le_of_surjective e.toMonoidHom e.surjective
    have h2 : Group.nilpotencyClass P ≤ Group.nilpotencyClass Q :=
      Group.nilpotencyClass_le_of_surjective e.symm.toMonoidHom e.symm.surjective
    omega
  refine ⟨n, hn, hcardQ, hclQ, k₁, k₂, hk11, hk1n, hk21, hk2n, fun heq ↦ hne ?_⟩
  have hmap : (Group.lcsTwoStepCentralizer P k₁).map e.toMonoidHom =
      (Group.lcsTwoStepCentralizer P k₂).map e.toMonoidHom := by
    rw [Group.map_twoStepCentralizer, Group.map_twoStepCentralizer, heq]
  exact Subgroup.map_injective e.injective hmap

/-- Isomorphic groups are simultaneously exceptional maximal-class $p$-groups. -/
theorem isExceptionalMaximalClassPGroup_congr {p : ℕ} {P Q : Type*} [Group P] [Group Q]
    (e : P ≃* Q) :
    IsExceptionalMaximalClassPGroup p P ↔ IsExceptionalMaximalClassPGroup p Q :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

namespace IsExceptionalMaximalClassPGroup

section Projections

variable {p : ℕ} {P : Type*} [Group P]

/-- Every exceptional maximal-class $p$-group is a maximal-class $p$-group. -/
theorem isMaximalClassPGroup (hP : IsExceptionalMaximalClassPGroup p P) :
    IsMaximalClassPGroup p P := by
  obtain ⟨n, hn, hcard, hcl, -⟩ := hP
  exact isMaximalClassPGroup_iff.mpr ⟨n, by omega, hcard, hcl⟩

/-- Every exceptional maximal-class $p$-group is a $p$-group. -/
theorem isPGroup (hP : IsExceptionalMaximalClassPGroup p P) : IsPGroup p P :=
  hP.isMaximalClassPGroup.isPGroup

/-- Every exceptional maximal-class $p$-group is nilpotent. -/
theorem isNilpotent (hP : IsExceptionalMaximalClassPGroup p P) : Group.IsNilpotent P :=
  hP.isMaximalClassPGroup.isNilpotent

/-- For prime $p$, every exceptional maximal-class $p$-group is finite. -/
theorem finite [Fact p.Prime] (hP : IsExceptionalMaximalClassPGroup p P) : Finite P :=
  hP.isMaximalClassPGroup.finite

/-- Sharpness of order threshold: if $P$ is an exceptional maximal-class $p$-group ($p$ prime) of
order $p^n$, then $5 \le n$ (no group of order $\le p^4$ is exceptional). -/
theorem five_le_of_natCard_eq_pow [Fact p.Prime] (hP : IsExceptionalMaximalClassPGroup p P)
    {n : ℕ} (hcard : Nat.card P = p ^ n) : 5 ≤ n := by
  obtain ⟨m, hm, hcard', -, k₁, k₂, hk11, hk1n, hk21, hk2n, hne⟩ := hP
  have hnm : n = m :=
    Nat.pow_right_injective (Fact.out : p.Prime).two_le (hcard.symm.trans hcard')
  by_contra hlt
  have hm4 : m = 4 := by omega
  have hk1 : k₁ = 1 := by omega
  have hk2 : k₂ = 1 := by omega
  subst hk1 hk2
  exact hne rfl

end Projections

end IsExceptionalMaximalClassPGroup

/-- For prime $p$, no group of order $p^n$ with $n \le 4$ is an exceptional maximal-class
$p$-group. -/
theorem not_isExceptionalMaximalClassPGroup_of_natCard_eq_pow_le_four {p : ℕ} [Fact p.Prime]
    {P : Type*} [Group P] {n : ℕ} (hcard : Nat.card P = p ^ n) (hn : n ≤ 4) :
    ¬ IsExceptionalMaximalClassPGroup p P := fun hP ↦ by
  have h5 := hP.five_le_of_natCard_eq_pow hcard
  omega

/-- For prime $p$, no group of order $p^4$ is an exceptional maximal-class $p$-group. -/
theorem not_isExceptionalMaximalClassPGroup_of_natCard_eq_pow_four {p : ℕ} [Fact p.Prime]
    {P : Type*} [Group P] (hcard : Nat.card P = p ^ 4) :
    ¬ IsExceptionalMaximalClassPGroup p P :=
  not_isExceptionalMaximalClassPGroup_of_natCard_eq_pow_le_four hcard le_rfl

end Exceptional

/-! ### 4. Dihedral $2$-Groups (Negative Family) and an Order-$5^6$ Exceptional Witness -/

section DihedralWitness

private lemma zpowers_r_one_le_twoStepCentralizer (n k : ℕ) (hk : 1 ≤ k) :
    Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup n) ≤
      Group.lcsTwoStepCentralizer (DihedralGroup n) k := by
  intro g hg
  rw [Group.mem_lcsTwoStepCentralizer_iff,
    DihedralGroup.lowerCentralSeries_top_eq_zpowers_r_two_pow hk]
  intro h hh
  obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  rw [DihedralGroup.r_zpow, DihedralGroup.r_zpow]
  have hcomm : ⁅DihedralGroup.r (1 * (a : ZMod n)),
      DihedralGroup.r ((2 : ZMod n) ^ k * (b : ZMod n))⁆ = 1 := by
    simp only [commutatorElement_def, DihedralGroup.r_mul_r, DihedralGroup.inv_r,
      DihedralGroup.one_def, DihedralGroup.r.injEq]
    ring
  rw [hcomm]
  exact one_mem _

/-- For every $m \ge 2$ and $1 \le k \le m - 2$, the $k$-th two-step centralizer of
`DihedralGroup (2 ^ m)` is the index-$2$ rotation subgroup
`Subgroup.zpowers (DihedralGroup.r 1)`. -/
theorem twoStepCentralizer_dihedralGroup_two_pow {m k : ℕ} (hm : 2 ≤ m)
    (hk1 : 1 ≤ k) (hkm : k ≤ m - 2) :
    Group.lcsTwoStepCentralizer (DihedralGroup (2 ^ m)) k =
      Subgroup.zpowers (DihedralGroup.r 1) := by
  refine le_antisymm ?_ (zpowers_r_one_le_twoStepCentralizer (2 ^ m) k hk1)
  have hsr_notMem : DihedralGroup.sr (0 : ZMod (2 ^ m)) ∉
      Group.lcsTwoStepCentralizer (DihedralGroup (2 ^ m)) k := by
    intro hmem
    rw [Group.mem_lcsTwoStepCentralizer_iff,
      DihedralGroup.lowerCentralSeries_top_eq_zpowers_r_two_pow hk1,
      DihedralGroup.lowerCentralSeries_top_eq_zpowers_r_two_pow (by omega : 1 ≤ k + 2)] at hmem
    have hcomm := hmem (DihedralGroup.r ((2 : ZMod (2 ^ m)) ^ k)) (Subgroup.mem_zpowers _)
    have hcalc : ⁅DihedralGroup.sr (0 : ZMod (2 ^ m)),
        DihedralGroup.r ((2 : ZMod (2 ^ m)) ^ k)⁆ =
        DihedralGroup.r (-((2 : ZMod (2 ^ m)) ^ (k + 1))) := by
      simp only [commutatorElement_def, DihedralGroup.sr_mul_r, DihedralGroup.inv_sr,
        DihedralGroup.inv_r, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_r,
        DihedralGroup.r.injEq, pow_succ']
      ring
    rw [hcalc] at hcomm
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hcomm
    rw [DihedralGroup.r_zpow, DihedralGroup.r.injEq] at hz
    have hzero : ((2 : ZMod (2 ^ m)) ^ (k + 1)) * (1 + 2 * (z : ZMod (2 ^ m))) = 0 := by
      calc
        ((2 : ZMod (2 ^ m)) ^ (k + 1)) * (1 + 2 * (z : ZMod (2 ^ m)))
            = (2 : ZMod (2 ^ m)) ^ (k + 1) + (2 : ZMod (2 ^ m)) ^ (k + 2) * z := by
              rw [pow_succ']; ring
        _ = (2 : ZMod (2 ^ m)) ^ (k + 1) + -((2 : ZMod (2 ^ m)) ^ (k + 1)) := by
              rw [hz.symm]
        _ = 0 := add_neg_cancel _
    have hdvd : ((2 ^ m : ℕ) : ℤ) ∣ (2 ^ (k + 1) : ℤ) * (1 + 2 * z) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact hzero
    have hpow_eq : ((2 ^ m : ℕ) : ℤ) = 2 ^ (k + 1) * 2 ^ (m - (k + 1)) := by
      norm_cast
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow_eq] at hdvd
    have hdvd2 : (2 ^ (m - (k + 1)) : ℤ) ∣ (1 + 2 * z) :=
      Int.dvd_of_mul_dvd_mul_left (by positivity) hdvd
    have h2dvd : (2 : ℤ) ∣ (1 + 2 * z) := by
      have hpow2 : (2 : ℤ) ∣ 2 ^ (m - (k + 1)) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m - (k + 1) by omega)
        rw [hd, pow_succ]
        exact dvd_mul_left 2 _
      exact dvd_trans hpow2 hdvd2
    omega
  intro g hg
  rcases g with i | i
  · exact Subgroup.mem_zpowers_iff.mpr ⟨(i.val : ℤ), by
      rw [DihedralGroup.r_zpow, one_mul]
      push_cast
      rw [ZMod.natCast_zmod_val]⟩
  · exfalso
    have hri : DihedralGroup.r i ∈ Group.lcsTwoStepCentralizer (DihedralGroup (2 ^ m)) k :=
      zpowers_r_one_le_twoStepCentralizer (2 ^ m) k hk1
        (Subgroup.mem_zpowers_iff.mpr ⟨(i.val : ℤ), by
          rw [DihedralGroup.r_zpow, one_mul]
          push_cast
          rw [ZMod.natCast_zmod_val]⟩)
    have hsr_eq : DihedralGroup.sr (0 : ZMod (2 ^ m)) =
        DihedralGroup.sr i * (DihedralGroup.r i)⁻¹ := by
      simp [DihedralGroup.inv_r, DihedralGroup.sr_mul_r]
    rw [hsr_eq] at hsr_notMem
    exact hsr_notMem (mul_mem hg (inv_mem hri))

/-- For every $m \ge 2$, the maximal-class $2$-group `DihedralGroup (2 ^ m)` is not
exceptional: all of its two-step centralizers coincide with
`Subgroup.zpowers (DihedralGroup.r 1)`. -/
theorem not_isExceptionalMaximalClassPGroup_two_dihedralGroup_two_pow {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsExceptionalMaximalClassPGroup 2 (DihedralGroup (2 ^ m)) := by
  rintro ⟨n, hn, hcard, -, k₁, k₂, hk11, hk1n, hk21, hk2n, hne⟩
  have hcard' : Nat.card (DihedralGroup (2 ^ m)) = 2 ^ (m + 1) := by
    rw [DihedralGroup.nat_card, pow_succ']
  have hnm : n = m + 1 := Nat.pow_right_injective le_rfl (hcard.symm.trans hcard')
  subst hnm
  have hm3 : 3 ≤ m := by omega
  rw [twoStepCentralizer_dihedralGroup_two_pow hm hk11 (by omega),
    twoStepCentralizer_dihedralGroup_two_pow hm hk21 (by omega)] at hne
  exact hne rfl

end DihedralWitness

/-! ### 5. Canonical Prime-Bundled Predicate in `namespace PaperLib` -/

namespace PaperLib

/-- Canonical predicate for an **exceptional maximal-class $p$-group**: $p$ is prime and $P$ is a
maximal-class $p$-group of order $p^n$ ($n \ge 4$) having at least two distinct two-step
centralizers $C_P(\gamma_{k+1}(P) / \gamma_{k+3}(P))$ for $1 \le k \le n - 3$ (equivalently
$C_P(\gamma_i(P) / \gamma_{i+2}(P))$ for $2 \le i \le n - 2$ in standard $1$-based indexing).

Bundling `p.Prime` rules out degenerate witnesses at `p = 0` (infinite nilpotent groups) and
composite `p`. -/
@[expose] def IsExceptionalMaximalClassPGroup (p : ℕ) (P : Type*) [Group P] : Prop :=
  p.Prime ∧ _root_.IsExceptionalMaximalClassPGroup p P

/-- Equivalence between `PaperLib.IsExceptionalMaximalClassPGroup` and the legacy predicate paired
with `p.Prime`. -/
theorem isExceptionalMaximalClassPGroup_iff_prime_and {p : ℕ} {P : Type*} [Group P] :
    PaperLib.IsExceptionalMaximalClassPGroup p P ↔
      p.Prime ∧ _root_.IsExceptionalMaximalClassPGroup p P :=
  Iff.rfl

/-- Expanded characterization of `PaperLib.IsExceptionalMaximalClassPGroup`. -/
theorem isExceptionalMaximalClassPGroup_iff {p : ℕ} {P : Type*} [Group P] :
    PaperLib.IsExceptionalMaximalClassPGroup p P ↔
      p.Prime ∧
        ∃ n : ℕ, 4 ≤ n ∧ Nat.card P = p ^ n ∧ Group.nilpotencyClass P = n - 1 ∧
          ∃ k₁ k₂ : ℕ, 1 ≤ k₁ ∧ k₁ ≤ n - 3 ∧ 1 ≤ k₂ ∧ k₂ ≤ n - 3 ∧
            Group.lcsTwoStepCentralizer P k₁ ≠ Group.lcsTwoStepCentralizer P k₂ :=
  Iff.rfl

/-- $1$-based indexing characterization of `PaperLib.IsExceptionalMaximalClassPGroup`. -/
theorem isExceptionalMaximalClassPGroup_iff_one_based {p : ℕ} {P : Type*} [Group P] :
    PaperLib.IsExceptionalMaximalClassPGroup p P ↔
      p.Prime ∧
        ∃ n : ℕ, 4 ≤ n ∧ Nat.card P = p ^ n ∧ Group.nilpotencyClass P = n - 1 ∧
          ∃ i₁ i₂ : ℕ, 2 ≤ i₁ ∧ i₁ ≤ n - 2 ∧ 2 ≤ i₂ ∧ i₂ ≤ n - 2 ∧
            Subgroup.centralizerMod (lowerCentralSeries (⊤ : Subgroup P) (i₁ - 1))
              (lowerCentralSeries (⊤ : Subgroup P) (i₁ + 1)) ≠
            Subgroup.centralizerMod (lowerCentralSeries (⊤ : Subgroup P) (i₂ - 1))
              (lowerCentralSeries (⊤ : Subgroup P) (i₂ + 1)) :=
  and_congr_right fun _ ↦ _root_.isExceptionalMaximalClassPGroup_iff_one_based

/-- Set-cardinality characterization of `PaperLib.IsExceptionalMaximalClassPGroup`. -/
theorem isExceptionalMaximalClassPGroup_iff_one_lt_ncard {p : ℕ} {P : Type*} [Group P] :
    PaperLib.IsExceptionalMaximalClassPGroup p P ↔
      p.Prime ∧
        ∃ n : ℕ, 4 ≤ n ∧ Nat.card P = p ^ n ∧ Group.nilpotencyClass P = n - 1 ∧
          1 < (IsMaximalClassPGroup.twoStepCentralizerSet P n).ncard :=
  and_congr_right fun _ ↦ _root_.isExceptionalMaximalClassPGroup_iff_one_lt_ncard

/-- A non-prime modulus cannot witness `PaperLib.IsExceptionalMaximalClassPGroup`. -/
theorem not_isExceptionalMaximalClassPGroup_of_not_prime {p : ℕ} {P : Type*} [Group P]
    (hp : ¬ p.Prime) : ¬ PaperLib.IsExceptionalMaximalClassPGroup p P :=
  fun hP ↦ hp hP.1

/-- Isomorphic groups are simultaneously exceptional maximal-class $p$-groups. -/
theorem isExceptionalMaximalClassPGroup_congr {p : ℕ} {P Q : Type*} [Group P] [Group Q]
    (e : P ≃* Q) :
    PaperLib.IsExceptionalMaximalClassPGroup p P ↔ PaperLib.IsExceptionalMaximalClassPGroup p Q :=
  and_congr_right fun _ ↦ _root_.isExceptionalMaximalClassPGroup_congr e

namespace IsExceptionalMaximalClassPGroup

variable {p : ℕ} {P : Type*} [Group P]

/-- The prime base of an exceptional maximal-class $p$-group is indeed prime. -/
theorem prime (hP : PaperLib.IsExceptionalMaximalClassPGroup p P) : p.Prime :=
  hP.1

/-- Transport of `PaperLib.IsExceptionalMaximalClassPGroup` along a multiplicative equivalence. -/
theorem of_mulEquiv {Q : Type*} [Group Q] (hP : PaperLib.IsExceptionalMaximalClassPGroup p P)
    (e : P ≃* Q) : PaperLib.IsExceptionalMaximalClassPGroup p Q :=
  ⟨hP.1, hP.2.of_mulEquiv e⟩

/-- Every exceptional maximal-class $p$-group is a maximal-class $p$-group. -/
theorem isMaximalClassPGroup (hP : PaperLib.IsExceptionalMaximalClassPGroup p P) :
    IsMaximalClassPGroup p P :=
  hP.2.isMaximalClassPGroup

/-- Every exceptional maximal-class $p$-group is a $p$-group. -/
theorem isPGroup (hP : PaperLib.IsExceptionalMaximalClassPGroup p P) : IsPGroup p P :=
  hP.2.isPGroup

/-- Every exceptional maximal-class $p$-group is nilpotent. -/
theorem isNilpotent (hP : PaperLib.IsExceptionalMaximalClassPGroup p P) : Group.IsNilpotent P :=
  hP.2.isNilpotent

/-- Every exceptional maximal-class $p$-group is finite (no external `[Fact p.Prime]` needed). -/
theorem finite (hP : PaperLib.IsExceptionalMaximalClassPGroup p P) : Finite P := by
  have : Fact p.Prime := ⟨hP.1⟩
  exact hP.2.finite

/-- Sharpness of the order threshold: if $P$ is an exceptional maximal-class $p$-group of order
$p^n$, then $5 \le n$ (no external `[Fact p.Prime]` needed). -/
theorem five_le_of_natCard_eq_pow (hP : PaperLib.IsExceptionalMaximalClassPGroup p P)
    {n : ℕ} (hcard : Nat.card P = p ^ n) : 5 ≤ n := by
  have : Fact p.Prime := ⟨hP.1⟩
  exact hP.2.five_le_of_natCard_eq_pow hcard

end IsExceptionalMaximalClassPGroup

/-- No group of order $p^n$ with $n \le 4$ is an exceptional maximal-class $p$-group. -/
theorem not_isExceptionalMaximalClassPGroup_of_natCard_eq_pow_le_four {p : ℕ}
    {P : Type*} [Group P] {n : ℕ} (hcard : Nat.card P = p ^ n) (hn : n ≤ 4) :
    ¬ PaperLib.IsExceptionalMaximalClassPGroup p P := fun hP ↦ by
  have h5 := hP.five_le_of_natCard_eq_pow hcard
  omega

/-- For every $m \ge 2$, `DihedralGroup (2 ^ m)` is not an exceptional maximal-class $2$-group. -/
theorem not_isExceptionalMaximalClassPGroup_two_dihedralGroup_two_pow {m : ℕ} (hm : 2 ≤ m) :
    ¬ PaperLib.IsExceptionalMaximalClassPGroup 2 (DihedralGroup (2 ^ m)) :=
  fun hP ↦ _root_.not_isExceptionalMaximalClassPGroup_two_dihedralGroup_two_pow hm hP.2

end PaperLib

section ExceptionalWitness

@[ext]
private structure Ex5 where
  t : ZMod 5
  v0 : ZMod 5
  v1 : ZMod 5
  v2 : ZMod 5
  v3 : ZMod 5
  z : ZMod 5

private def ex5Shift (t : ZMod 5) (v0 v1 v2 v3 : ZMod 5) :
    ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 :=
  (v0, v1 + t * v0, v2 + t * v1 + 3 * t ^ 2 * v0,
    v3 + t * v2 + 3 * t ^ 2 * v1 + t ^ 3 * v0)

private def ex5Form (u0 u1 u2 u3 v0 v1 v2 v3 : ZMod 5) : ZMod 5 :=
  u0 * v3 - u1 * v2 + u2 * v1 - u3 * v0

private lemma zmod5_five : (5 : ZMod 5) = 0 := rfl

private lemma ex5Shift_zero (v0 v1 v2 v3 : ZMod 5) :
    ex5Shift 0 v0 v1 v2 v3 = (v0, v1, v2, v3) := by
  simp [ex5Shift]

private lemma ex5Shift_add (t₁ t₂ v0 v1 v2 v3 : ZMod 5) :
    let w := ex5Shift t₂ v0 v1 v2 v3
    ex5Shift t₁ w.1 w.2.1 w.2.2.1 w.2.2.2 = ex5Shift (t₁ + t₂) v0 v1 v2 v3 := by
  dsimp [ex5Shift]
  refine Prod.ext rfl (Prod.ext (by ring) (Prod.ext ?_ ?_))
  · apply sub_eq_zero.mp
    calc
      (v2 + t₂ * v1 + 3 * t₂ ^ 2 * v0 + t₁ * (v1 + t₂ * v0) + 3 * t₁ ^ 2 * v0) -
          (v2 + (t₁ + t₂) * v1 + 3 * (t₁ + t₂) ^ 2 * v0)
          = -(5 : ZMod 5) * (t₁ * t₂ * v0) := by ring
      _ = 0 := by rw [zmod5_five, neg_zero, zero_mul]
  · apply sub_eq_zero.mp
    calc
      (v3 + t₂ * v2 + 3 * t₂ ^ 2 * v1 + t₂ ^ 3 * v0 +
            t₁ * (v2 + t₂ * v1 + 3 * t₂ ^ 2 * v0) + 3 * t₁ ^ 2 * (v1 + t₂ * v0) +
            t₁ ^ 3 * v0) -
          (v3 + (t₁ + t₂) * v2 + 3 * (t₁ + t₂) ^ 2 * v1 + (t₁ + t₂) ^ 3 * v0)
          = (5 : ZMod 5) * (-(t₁ * t₂ * v1)) := by ring
      _ = 0 := by rw [zmod5_five, zero_mul]

private lemma ex5Form_shift (t u0 u1 u2 u3 v0 v1 v2 v3 : ZMod 5) :
    let u := ex5Shift t u0 u1 u2 u3
    let v := ex5Shift t v0 v1 v2 v3
    ex5Form u.1 u.2.1 u.2.2.1 u.2.2.2 v.1 v.2.1 v.2.2.1 v.2.2.2 =
      ex5Form u0 u1 u2 u3 v0 v1 v2 v3 := by
  dsimp [ex5Shift, ex5Form]
  apply sub_eq_zero.mp
  calc
    (u0 * (v3 + t * v2 + 3 * t ^ 2 * v1 + t ^ 3 * v0) -
        (u1 + t * u0) * (v2 + t * v1 + 3 * t ^ 2 * v0) +
        (u2 + t * u1 + 3 * t ^ 2 * u0) * (v1 + t * v0) -
        (u3 + t * u2 + 3 * t ^ 2 * u1 + t ^ 3 * u0) * v0) -
      (u0 * v3 - u1 * v2 + u2 * v1 - u3 * v0)
        = (5 : ZMod 5) * (t ^ 2 * (u0 * v1 - u1 * v0)) := by ring
    _ = 0 := by rw [zmod5_five, zero_mul]

private lemma ex5Form_add_left (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ZMod 5) :
    ex5Form (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) c0 c1 c2 c3 =
      ex5Form a0 a1 a2 a3 c0 c1 c2 c3 + ex5Form b0 b1 b2 b3 c0 c1 c2 c3 := by
  dsimp [ex5Form]; ring

private lemma ex5Form_add_right (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ZMod 5) :
    ex5Form a0 a1 a2 a3 (b0 + c0) (b1 + c1) (b2 + c2) (b3 + c3) =
      ex5Form a0 a1 a2 a3 b0 b1 b2 b3 + ex5Form a0 a1 a2 a3 c0 c1 c2 c3 := by
  dsimp [ex5Form]; ring

private instance : One Ex5 where
  one := ⟨0, 0, 0, 0, 0, 0⟩

private instance : Mul Ex5 where
  mul g h :=
    let w := ex5Shift g.t h.v0 h.v1 h.v2 h.v3
    ⟨g.t + h.t, g.v0 + w.1, g.v1 + w.2.1, g.v2 + w.2.2.1, g.v3 + w.2.2.2,
      g.z + h.z + ex5Form g.v0 g.v1 g.v2 g.v3 w.1 w.2.1 w.2.2.1 w.2.2.2⟩

private instance : Inv Ex5 where
  inv g :=
    let w := ex5Shift (-g.t) (-g.v0) (-g.v1) (-g.v2) (-g.v3)
    ⟨-g.t, w.1, w.2.1, w.2.2.1, w.2.2.2, -g.z⟩

private lemma ex5_one_t : (1 : Ex5).t = 0 := rfl

private lemma ex5_one_v0 : (1 : Ex5).v0 = 0 := rfl

private lemma ex5_one_v1 : (1 : Ex5).v1 = 0 := rfl

private lemma ex5_one_v2 : (1 : Ex5).v2 = 0 := rfl

private lemma ex5_one_v3 : (1 : Ex5).v3 = 0 := rfl

private lemma ex5_one_z : (1 : Ex5).z = 0 := rfl

private lemma ex5_mul_t (g h : Ex5) : (g * h).t = g.t + h.t := rfl

private lemma ex5_mul_v0 (g h : Ex5) : (g * h).v0 = g.v0 + h.v0 := rfl

private lemma ex5_mul_v1 (g h : Ex5) : (g * h).v1 = g.v1 + (h.v1 + g.t * h.v0) := rfl

private lemma ex5_mul_v2 (g h : Ex5) :
    (g * h).v2 = g.v2 + (h.v2 + g.t * h.v1 + 3 * g.t ^ 2 * h.v0) := rfl

private lemma ex5_mul_v3 (g h : Ex5) :
    (g * h).v3 = g.v3 + (h.v3 + g.t * h.v2 + 3 * g.t ^ 2 * h.v1 + g.t ^ 3 * h.v0) := rfl

private lemma ex5_mul_z (g h : Ex5) :
    (g * h).z = g.z + h.z + ex5Form g.v0 g.v1 g.v2 g.v3
      (ex5Shift g.t h.v0 h.v1 h.v2 h.v3).1
      (ex5Shift g.t h.v0 h.v1 h.v2 h.v3).2.1
      (ex5Shift g.t h.v0 h.v1 h.v2 h.v3).2.2.1
      (ex5Shift g.t h.v0 h.v1 h.v2 h.v3).2.2.2 := rfl

private lemma ex5_inv_t (g : Ex5) : (g⁻¹).t = -g.t := rfl

private lemma ex5_inv_v0 (g : Ex5) : (g⁻¹).v0 = -g.v0 := rfl

private lemma ex5_inv_v1 (g : Ex5) : (g⁻¹).v1 = -g.v1 + g.t * g.v0 := by
  change -g.v1 + -g.t * -g.v0 = -g.v1 + g.t * g.v0; ring

private lemma ex5_inv_v2 (g : Ex5) :
    (g⁻¹).v2 = -g.v2 + g.t * g.v1 - 3 * g.t ^ 2 * g.v0 := by
  change -g.v2 + -g.t * -g.v1 + 3 * (-g.t) ^ 2 * -g.v0 = -g.v2 + g.t * g.v1 - 3 * g.t ^ 2 * g.v0
  ring

private lemma ex5_inv_v3 (g : Ex5) :
    (g⁻¹).v3 = -g.v3 + g.t * g.v2 - 3 * g.t ^ 2 * g.v1 + g.t ^ 3 * g.v0 := by
  change -g.v3 + -g.t * -g.v2 + 3 * (-g.t) ^ 2 * -g.v1 + (-g.t) ^ 3 * -g.v0 =
    -g.v3 + g.t * g.v2 - 3 * g.t ^ 2 * g.v1 + g.t ^ 3 * g.v0
  ring

private lemma ex5_inv_z (g : Ex5) : (g⁻¹).z = -g.z := rfl

private instance : Group Ex5 where
  mul_assoc a b c := by
    have hshift : ∀ t x0 x1 x2 x3 y0 y1 y2 y3 : ZMod 5,
        let sx := ex5Shift t x0 x1 x2 x3
        let sy := ex5Shift t y0 y1 y2 y3
        ex5Shift t (x0 + y0) (x1 + y1) (x2 + y2) (x3 + y3) =
          (sx.1 + sy.1, sx.2.1 + sy.2.1, sx.2.2.1 + sy.2.2.1, sx.2.2.2 + sy.2.2.2) := by
      intro t x0 x1 x2 x3 y0 y1 y2 y3
      dsimp [ex5Shift]
      refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
    have hsc := ex5Shift_add a.t b.t c.v0 c.v1 c.v2 c.v3
    have hlin := hshift a.t b.v0 b.v1 b.v2 b.v3
      (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).1 (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).2.1
      (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).2.2.1 (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).2.2.2
    have hform_shift := ex5Form_shift a.t b.v0 b.v1 b.v2 b.v3
      (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).1 (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).2.1
      (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).2.2.1 (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).2.2.2
    have hbc_shift : ex5Shift a.t (b * c).v0 (b * c).v1 (b * c).v2 (b * c).v3 =
        ((ex5Shift a.t b.v0 b.v1 b.v2 b.v3).1 + (ex5Shift (a.t + b.t) c.v0 c.v1 c.v2 c.v3).1,
         (ex5Shift a.t b.v0 b.v1 b.v2 b.v3).2.1 +
           (ex5Shift (a.t + b.t) c.v0 c.v1 c.v2 c.v3).2.1,
         (ex5Shift a.t b.v0 b.v1 b.v2 b.v3).2.2.1 +
           (ex5Shift (a.t + b.t) c.v0 c.v1 c.v2 c.v3).2.2.1,
         (ex5Shift a.t b.v0 b.v1 b.v2 b.v3).2.2.2 +
           (ex5Shift (a.t + b.t) c.v0 c.v1 c.v2 c.v3).2.2.2) := by
      change ex5Shift a.t (b.v0 + (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).1)
        (b.v1 + (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).2.1)
        (b.v2 + (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).2.2.1)
        (b.v3 + (ex5Shift b.t c.v0 c.v1 c.v2 c.v3).2.2.2) = _
      rw [hlin, hsc]
    ext
    · simp only [ex5_mul_t]; ring
    · simp only [ex5_mul_v0]; ring
    · simp only [ex5_mul_v1, ex5_mul_t, ex5_mul_v0]; ring
    · apply sub_eq_zero.mp
      simp only [ex5_mul_v2, ex5_mul_v1, ex5_mul_v0, ex5_mul_t]
      calc
        _ = (5 : ZMod 5) * (a.t * b.t * c.v0) := by ring
        _ = 0 := by rw [zmod5_five, zero_mul]
    · apply sub_eq_zero.mp
      simp only [ex5_mul_v3, ex5_mul_v2, ex5_mul_v1, ex5_mul_v0, ex5_mul_t]
      calc
        _ = (5 : ZMod 5) * (a.t * b.t * c.v1) := by ring
        _ = 0 := by rw [zmod5_five, zero_mul]
    · simp only [ex5_mul_z, ex5_mul_t]
      change a.z + b.z + ex5Form a.v0 a.v1 a.v2 a.v3 _ _ _ _ + c.z +
          ex5Form (a.v0 + (ex5Shift a.t b.v0 b.v1 b.v2 b.v3).1)
            (a.v1 + (ex5Shift a.t b.v0 b.v1 b.v2 b.v3).2.1)
            (a.v2 + (ex5Shift a.t b.v0 b.v1 b.v2 b.v3).2.2.1)
            (a.v3 + (ex5Shift a.t b.v0 b.v1 b.v2 b.v3).2.2.2)
            (ex5Shift (a.t + b.t) c.v0 c.v1 c.v2 c.v3).1
            (ex5Shift (a.t + b.t) c.v0 c.v1 c.v2 c.v3).2.1
            (ex5Shift (a.t + b.t) c.v0 c.v1 c.v2 c.v3).2.2.1
            (ex5Shift (a.t + b.t) c.v0 c.v1 c.v2 c.v3).2.2.2 =
        a.z + (b.z + c.z + ex5Form b.v0 b.v1 b.v2 b.v3 _ _ _ _) +
          ex5Form a.v0 a.v1 a.v2 a.v3
            (ex5Shift a.t (b * c).v0 (b * c).v1 (b * c).v2 (b * c).v3).1
            (ex5Shift a.t (b * c).v0 (b * c).v1 (b * c).v2 (b * c).v3).2.1
            (ex5Shift a.t (b * c).v0 (b * c).v1 (b * c).v2 (b * c).v3).2.2.1
            (ex5Shift a.t (b * c).v0 (b * c).v1 (b * c).v2 (b * c).v3).2.2.2
      rw [hbc_shift, ex5Form_add_left, ex5Form_add_right, ← hsc, hform_shift]
      ring
  one_mul a := by
    ext
    · simp [ex5_mul_t, ex5_one_t]
    · simp [ex5_mul_v0, ex5_one_v0]
    · simp [ex5_mul_v1, ex5_one_v1, ex5_one_t]
    · simp [ex5_mul_v2, ex5_one_v2, ex5_one_t]
    · simp [ex5_mul_v3, ex5_one_v3, ex5_one_t]
    · simp [ex5_mul_z, ex5_one_z, ex5_one_v0, ex5_one_v1, ex5_one_v2, ex5_one_v3, ex5Form]
  mul_one a := by
    ext
    · simp [ex5_mul_t, ex5_one_t]
    · simp [ex5_mul_v0, ex5_one_v0]
    · simp [ex5_mul_v1, ex5_one_v1, ex5_one_v0]
    · simp [ex5_mul_v2, ex5_one_v2, ex5_one_v1, ex5_one_v0]
    · simp [ex5_mul_v3, ex5_one_v3, ex5_one_v2, ex5_one_v1, ex5_one_v0]
    · simp [ex5_mul_z, ex5_one_z, ex5_one_v0, ex5_one_v1, ex5_one_v2, ex5_one_v3,
        ex5Shift, ex5Form]
  inv_mul_cancel a := by
    ext
    · simp [ex5_mul_t, ex5_inv_t, ex5_one_t]
    · simp [ex5_mul_v0, ex5_inv_v0, ex5_one_v0]
    · simp only [ex5_mul_v1, ex5_inv_v1, ex5_inv_t, ex5_one_v1]; ring
    · simp only [ex5_mul_v2, ex5_inv_v2, ex5_inv_t, ex5_one_v2]; ring
    · simp only [ex5_mul_v3, ex5_inv_v3, ex5_inv_t, ex5_one_v3]; ring
    · simp only [ex5_mul_z, ex5_inv_z, ex5_inv_t, ex5_one_z, ex5Form, ex5Shift,
        ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3]
      ring

private def ex5Equiv : Ex5 ≃ ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 where
  toFun g := (g.t, g.v0, g.v1, g.v2, g.v3, g.z)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma natCard_ex5 : Nat.card Ex5 = 5 ^ 6 := by
  rw [Nat.card_congr ex5Equiv]
  norm_num

private def ex5τ : Ex5 := ⟨1, 0, 0, 0, 0, 0⟩

private def ex5x0 : Ex5 := ⟨0, 1, 0, 0, 0, 0⟩

private def ex5x1 : Ex5 := ⟨0, 0, 1, 0, 0, 0⟩

private def ex5x2 : Ex5 := ⟨0, 0, 0, 1, 0, 0⟩

private def ex5x3 : Ex5 := ⟨0, 0, 0, 0, 1, 0⟩

private def ex5zGen : Ex5 := ⟨0, 0, 0, 0, 0, 1⟩

private def ex5L1 : Subgroup Ex5 where
  carrier := { g | g.t = 0 ∧ g.v0 = 0 }
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := fun {a b} ha hb ↦
    ⟨by simp [ex5_mul_t, ha.1, hb.1], by simp [ex5_mul_v0, ha.2, hb.2]⟩
  inv_mem' := fun {a} ha ↦
    ⟨by simp [ex5_inv_t, ha.1], by simp [ex5_inv_v0, ha.2]⟩

private def ex5L2 : Subgroup Ex5 where
  carrier := { g | g.t = 0 ∧ g.v0 = 0 ∧ g.v1 = 0 }
  one_mem' := ⟨rfl, rfl, rfl⟩
  mul_mem' := fun {a b} ha hb ↦
    ⟨by simp [ex5_mul_t, ha.1, hb.1],
     by simp [ex5_mul_v0, ha.2.1, hb.2.1],
     by simp [ex5_mul_v1, ha.1, ha.2.2, hb.2.2]⟩
  inv_mem' := fun {a} ha ↦
    ⟨by simp [ex5_inv_t, ha.1],
     by simp [ex5_inv_v0, ha.2.1],
     by simp [ex5_inv_v1, ha.1, ha.2.2]⟩

private def ex5L3 : Subgroup Ex5 where
  carrier := { g | g.t = 0 ∧ g.v0 = 0 ∧ g.v1 = 0 ∧ g.v2 = 0 }
  one_mem' := ⟨rfl, rfl, rfl, rfl⟩
  mul_mem' := fun {a b} ha hb ↦
    ⟨by simp [ex5_mul_t, ha.1, hb.1],
     by simp [ex5_mul_v0, ha.2.1, hb.2.1],
     by simp [ex5_mul_v1, ha.1, ha.2.2.1, hb.2.2.1],
     by simp [ex5_mul_v2, ha.1, ha.2.2.2, hb.2.2.2]⟩
  inv_mem' := fun {a} ha ↦
    ⟨by simp [ex5_inv_t, ha.1],
     by simp [ex5_inv_v0, ha.2.1],
     by simp [ex5_inv_v1, ha.1, ha.2.2.1],
     by simp [ex5_inv_v2, ha.1, ha.2.2.2]⟩

private def ex5L4 : Subgroup Ex5 where
  carrier := { g | g.t = 0 ∧ g.v0 = 0 ∧ g.v1 = 0 ∧ g.v2 = 0 ∧ g.v3 = 0 }
  one_mem' := ⟨rfl, rfl, rfl, rfl, rfl⟩
  mul_mem' := fun {a b} ha hb ↦
    ⟨by simp [ex5_mul_t, ha.1, hb.1],
     by simp [ex5_mul_v0, ha.2.1, hb.2.1],
     by simp [ex5_mul_v1, ha.1, ha.2.2.1, hb.2.2.1],
     by simp [ex5_mul_v2, ha.1, ha.2.2.2.1, hb.2.2.2.1],
     by simp [ex5_mul_v3, ha.1, ha.2.2.2.2, hb.2.2.2.2]⟩
  inv_mem' := fun {a} ha ↦
    ⟨by simp [ex5_inv_t, ha.1],
     by simp [ex5_inv_v0, ha.2.1],
     by simp [ex5_inv_v1, ha.1, ha.2.2.1],
     by simp [ex5_inv_v2, ha.1, ha.2.2.2.1],
     by simp [ex5_inv_v3, ha.1, ha.2.2.2.2]⟩

private lemma ex5_commutator_t_v0 (x y : Ex5) :
    ⁅x, y⁆.t = 0 ∧ ⁅x, y⁆.v0 = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [commutatorElement_def, ex5_mul_t, ex5_inv_t]; ring
  · simp only [commutatorElement_def, ex5_mul_v0, ex5_inv_v0]; ring

private lemma ex5_commutator_L1 {x y : Ex5} (hx : x ∈ ex5L1) :
    ⁅x, y⁆ ∈ ex5L2 := by
  rcases ex5_commutator_t_v0 x y with ⟨ht, hv0⟩
  refine ⟨ht, hv0, ?_⟩
  rcases hx with ⟨hxt, hxv0⟩
  simp only [commutatorElement_def, ex5_mul_v1, ex5_mul_t,
    ex5_inv_t, ex5_inv_v0, ex5_inv_v1, hxt, hxv0]
  ring

private lemma ex5_commutator_L2 {x y : Ex5} (hx : x ∈ ex5L2) :
    ⁅x, y⁆ ∈ ex5L3 := by
  have hx1 : x ∈ ex5L1 := ⟨hx.1, hx.2.1⟩
  rcases ex5_commutator_L1 hx1 with ⟨ht, hv0, hv1⟩
  refine ⟨ht, hv0, hv1, ?_⟩
  rcases hx with ⟨hxt, hxv0, hxv1⟩
  simp only [commutatorElement_def, ex5_mul_v2, ex5_mul_t,
    ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, hxt, hxv0, hxv1]
  trans (-(5 : ZMod 5) * (y.v0 * y.t ^ 2))
  · ring
  · rw [zmod5_five, neg_zero, zero_mul]

private lemma ex5_commutator_L3 {x y : Ex5} (hx : x ∈ ex5L3) :
    ⁅x, y⁆ ∈ ex5L4 := by
  have hx2 : x ∈ ex5L2 := ⟨hx.1, hx.2.1, hx.2.2.1⟩
  rcases ex5_commutator_L2 hx2 with ⟨ht, hv0, hv1, hv2⟩
  refine ⟨ht, hv0, hv1, hv2, ?_⟩
  rcases hx with ⟨hxt, hxv0, hxv1, hxv2⟩
  simp only [commutatorElement_def, ex5_mul_v3, ex5_mul_t,
    ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, hxt, hxv0, hxv1, hxv2]
  trans (-(5 : ZMod 5) * (y.v1 * y.t ^ 2))
  · ring
  · rw [zmod5_five, neg_zero, zero_mul]

private lemma ex5_commutator_L4 {x y : Ex5} (hx : x ∈ ex5L4) :
    ⁅x, y⁆ = 1 := by
  rcases hx with ⟨hxt, hxv0, hxv1, hxv2, hxv3⟩
  ext
  · simp [commutatorElement_def, ex5_mul_t, ex5_inv_t, ex5_one_t]
  · simp [commutatorElement_def, ex5_mul_v0, ex5_inv_v0, ex5_one_v0]
  · simp [commutatorElement_def, ex5_mul_v1, ex5_mul_t,
      ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_one_v1, hxt, hxv0, hxv1]
  · simp only [commutatorElement_def, ex5_mul_v2, ex5_mul_t,
      ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_one_v2, hxt, hxv0, hxv1, hxv2]
    trans (-(5 : ZMod 5) * (y.t ^ 2 * y.v0))
    · ring
    · rw [zmod5_five, neg_zero, zero_mul]
  · simp only [commutatorElement_def, ex5_mul_v3, ex5_mul_t,
      ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_one_v3,
      hxt, hxv0, hxv1, hxv2, hxv3]
    trans (-(5 : ZMod 5) * (y.t ^ 2 * y.v1))
    · ring
    · rw [zmod5_five, neg_zero, zero_mul]
  · simp only [commutatorElement_def, ex5_mul_z, ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2,
      ex5_mul_v3, ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_inv_z,
      ex5_one_z, ex5Shift, ex5Form, hxt, hxv0, hxv1, hxv2, hxv3]
    ring

private lemma ex5_comm_τ_x2 : ⁅ex5τ, ex5x2⁆ = ex5x3 := by
  ext <;> simp [commutatorElement_def, ex5τ, ex5x2, ex5x3,
    ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3, ex5_mul_z,
    ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_inv_z, ex5Shift, ex5Form]

private lemma ex5_comm_τ_x1 : ⁅ex5τ, ex5x1⁆ = ⟨0, 0, 0, 1, 3, 4⟩ := by
  ext <;> simp only [commutatorElement_def, ex5τ, ex5x1,
    ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3, ex5_mul_z,
    ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_inv_z, ex5Shift, ex5Form] <;>
    decide

private lemma ex5_comm_τ_x0 : ⁅ex5τ, ex5x0⁆ = ⟨0, 0, 1, 3, 1, 1⟩ := by
  ext <;> simp only [commutatorElement_def, ex5τ, ex5x0,
    ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3, ex5_mul_z,
    ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_inv_z, ex5Shift, ex5Form] <;>
    decide

private lemma ex5_comm_x0_x3 : ⁅ex5x0, ex5x3⁆ = ⟨0, 0, 0, 0, 0, 2⟩ := by
  ext <;> simp only [commutatorElement_def, ex5x0, ex5x3,
    ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3, ex5_mul_z,
    ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_inv_z, ex5Shift, ex5Form] <;>
    decide

private lemma ex5_comm_x1_x2 : ⁅ex5x1, ex5x2⁆ = ⟨0, 0, 0, 0, 0, 3⟩ := by
  ext <;> simp only [commutatorElement_def, ex5x1, ex5x2,
    ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3, ex5_mul_z,
    ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_inv_z, ex5Shift, ex5Form] <;>
    decide

private lemma ex5_comm_x2_x1 : ⁅ex5x2, ex5x1⁆ = ⟨0, 0, 0, 0, 0, 2⟩ := by
  ext <;> simp only [commutatorElement_def, ex5x1, ex5x2,
    ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3, ex5_mul_z,
    ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_inv_z, ex5Shift, ex5Form] <;>
    decide

private lemma ex5_comm_x3_x0 : ⁅ex5x3, ex5x0⁆ = ⟨0, 0, 0, 0, 0, 3⟩ := by
  ext <;> simp only [commutatorElement_def, ex5x0, ex5x3,
    ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3, ex5_mul_z,
    ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_inv_z, ex5Shift, ex5Form] <;>
    decide

private lemma ex5_zGen_pow (k : ℕ) : ex5zGen ^ k = ⟨0, 0, 0, 0, 0, k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih]
    ext <;> simp [ex5zGen, ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3, ex5_mul_z,
      ex5Shift, ex5Form]

private lemma ex5_x3_pow (k : ℕ) : ex5x3 ^ k = ⟨0, 0, 0, 0, k, 0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih]
    ext <;> simp [ex5x3, ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3, ex5_mul_z,
      ex5Shift, ex5Form]

private lemma ex5_x2_pow (k : ℕ) : ex5x2 ^ k = ⟨0, 0, 0, k, 0, 0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih]
    ext <;> simp [ex5x2, ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3, ex5_mul_z,
      ex5Shift, ex5Form]

private lemma ex5_x1_pow (k : ℕ) : ex5x1 ^ k = ⟨0, 0, k, 0, 0, 0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih]
    ext <;> simp [ex5x1, ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3, ex5_mul_z,
      ex5Shift, ex5Form]

private lemma ex5_lcs_1 : lowerCentralSeries (⊤ : Subgroup Ex5) 1 = ex5L1 := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.top_lowerCentralSeries_one]
    exact Subgroup.commutator_le.mpr fun x _ y _ ↦ ex5_commutator_t_v0 x y
  · have h3 : ex5x3 ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 1 := by
      rw [← ex5_comm_τ_x2]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hz2 : (⟨0, 0, 0, 0, 0, 2⟩ : Ex5) ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 1 := by
      rw [← ex5_comm_x0_x3]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hz1 : ex5zGen ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 1 := by
      have hpow : (⟨0, 0, 0, 0, 0, 2⟩ : Ex5) ^ 3 = ex5zGen := by
        rw [show (⟨0, 0, 0, 0, 0, 2⟩ : Ex5) = ex5zGen ^ 2 by rw [ex5_zGen_pow]; rfl,
          ← pow_mul, ex5_zGen_pow]
        ext <;> decide
      exact hpow ▸ Subgroup.pow_mem _ hz2 3
    have h2 : ex5x2 ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 1 := by
      have hprod : (⟨0, 0, 0, 1, 3, 4⟩ : Ex5) * (ex5x3 ^ 3 * ex5zGen ^ 4)⁻¹ = ex5x2 := by
        rw [ex5_x3_pow, ex5_zGen_pow]
        ext <;> simp only [ex5x2, ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3,
          ex5_mul_z, ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_inv_z,
          ex5Shift, ex5Form] <;> decide
      rw [← hprod, ← ex5_comm_τ_x1]
      exact Subgroup.mul_mem _
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
        (Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.pow_mem _ h3 3)
          (Subgroup.pow_mem _ hz1 4)))
    have h1 : ex5x1 ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 1 := by
      have hprod : (⟨0, 0, 1, 3, 1, 1⟩ : Ex5) *
          (ex5x2 ^ 3 * ex5x3 * ex5zGen ^ 4)⁻¹ = ex5x1 := by
        rw [ex5_x2_pow, ex5_zGen_pow]
        ext <;> simp only [ex5x1, ex5x3, ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2,
          ex5_mul_v3, ex5_mul_z, ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3,
          ex5_inv_z, ex5Shift, ex5Form] <;> decide
      rw [← hprod, ← ex5_comm_τ_x0]
      exact Subgroup.mul_mem _
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
        (Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
          (Subgroup.pow_mem _ h2 3) h3) (Subgroup.pow_mem _ hz1 4)))
    intro g hg
    rcases hg with ⟨ht, hv0⟩
    have hfac : g = ex5x1 ^ g.v1.val * ex5x2 ^ g.v2.val * ex5x3 ^ g.v3.val *
        ex5zGen ^ (g.z + g.v1 * g.v2).val := by
      rw [ex5_x1_pow, ex5_x2_pow, ex5_x3_pow, ex5_zGen_pow]
      ext <;> simp [ht, hv0, ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3,
        ex5_mul_z, ex5Shift, ex5Form]
    rw [hfac]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.pow_mem _ h1 _) (Subgroup.pow_mem _ h2 _)) (Subgroup.pow_mem _ h3 _))
      (Subgroup.pow_mem _ hz1 _)

private lemma ex5_lcs_2 : lowerCentralSeries (⊤ : Subgroup Ex5) 2 = ex5L2 := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.lowerCentralSeries_succ, ex5_lcs_1]
    exact Subgroup.commutator_le.mpr fun x hx y _ ↦ ex5_commutator_L1 hx
  · have hx1_in : ex5x1 ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 1 := by
      rw [ex5_lcs_1]; exact ⟨rfl, rfl⟩
    have hx2_in : ex5x2 ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 1 := by
      rw [ex5_lcs_1]; exact ⟨rfl, rfl⟩
    have h3 : ex5x3 ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 2 := by
      rw [Subgroup.lowerCentralSeries_succ, ← ex5_comm_τ_x2]
      have : ⁅ex5x2, ex5τ⁆⁻¹ = ⁅ex5τ, ex5x2⁆ := commutatorElement_inv ex5x2 ex5τ
      rw [← this]
      exact Subgroup.inv_mem _
        (Subgroup.commutator_mem_commutator hx2_in (Subgroup.mem_top _))
    have hz3 : (⟨0, 0, 0, 0, 0, 3⟩ : Ex5) ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 2 := by
      rw [Subgroup.lowerCentralSeries_succ, ← ex5_comm_x1_x2]
      exact Subgroup.commutator_mem_commutator hx1_in (Subgroup.mem_top _)
    have hz1 : ex5zGen ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 2 := by
      have hpow : (⟨0, 0, 0, 0, 0, 3⟩ : Ex5) ^ 2 = ex5zGen := by
        rw [show (⟨0, 0, 0, 0, 0, 3⟩ : Ex5) = ex5zGen ^ 3 by rw [ex5_zGen_pow]; rfl,
          ← pow_mul, ex5_zGen_pow]
        ext <;> decide
      exact hpow ▸ Subgroup.pow_mem _ hz3 2
    have h2 : ex5x2 ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 2 := by
      have hprod : (⟨0, 0, 0, 1, 3, 4⟩ : Ex5) * (ex5x3 ^ 3 * ex5zGen ^ 4)⁻¹ = ex5x2 := by
        rw [ex5_x3_pow, ex5_zGen_pow]
        ext <;> simp only [ex5x2, ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3,
          ex5_mul_z, ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_inv_z,
          ex5Shift, ex5Form] <;> decide
      rw [← hprod, ← ex5_comm_τ_x1]
      have hcomm_in : ⁅ex5τ, ex5x1⁆ ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 2 := by
        rw [Subgroup.lowerCentralSeries_succ, ← commutatorElement_inv ex5x1 ex5τ]
        exact Subgroup.inv_mem _
          (Subgroup.commutator_mem_commutator hx1_in (Subgroup.mem_top _))
      exact Subgroup.mul_mem _ hcomm_in
        (Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.pow_mem _ h3 3)
          (Subgroup.pow_mem _ hz1 4)))
    intro g hg
    rcases hg with ⟨ht, hv0, hv1⟩
    have hfac : g = ex5x2 ^ g.v2.val * ex5x3 ^ g.v3.val * ex5zGen ^ g.z.val := by
      rw [ex5_x2_pow, ex5_x3_pow, ex5_zGen_pow]
      ext <;> simp [ht, hv0, hv1, ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3,
        ex5_mul_z, ex5Shift, ex5Form]
    rw [hfac]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.pow_mem _ h2 _) (Subgroup.pow_mem _ h3 _)) (Subgroup.pow_mem _ hz1 _)

private lemma ex5_lcs_3 : lowerCentralSeries (⊤ : Subgroup Ex5) 3 = ex5L3 := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.lowerCentralSeries_succ, ex5_lcs_2]
    exact Subgroup.commutator_le.mpr fun x hx y _ ↦ ex5_commutator_L2 hx
  · have hx2_in : ex5x2 ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 2 := by
      rw [ex5_lcs_2]; exact ⟨rfl, rfl, rfl⟩
    have h3 : ex5x3 ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 3 := by
      rw [Subgroup.lowerCentralSeries_succ, ← ex5_comm_τ_x2, ← commutatorElement_inv ex5x2 ex5τ]
      exact Subgroup.inv_mem _
        (Subgroup.commutator_mem_commutator hx2_in (Subgroup.mem_top _))
    have hz2 : (⟨0, 0, 0, 0, 0, 2⟩ : Ex5) ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 3 := by
      rw [Subgroup.lowerCentralSeries_succ, ← ex5_comm_x2_x1]
      exact Subgroup.commutator_mem_commutator hx2_in (Subgroup.mem_top _)
    have hz1 : ex5zGen ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 3 := by
      have hpow : (⟨0, 0, 0, 0, 0, 2⟩ : Ex5) ^ 3 = ex5zGen := by
        rw [show (⟨0, 0, 0, 0, 0, 2⟩ : Ex5) = ex5zGen ^ 2 by rw [ex5_zGen_pow]; rfl,
          ← pow_mul, ex5_zGen_pow]
        ext <;> decide
      exact hpow ▸ Subgroup.pow_mem _ hz2 3
    intro g hg
    rcases hg with ⟨ht, hv0, hv1, hv2⟩
    have hfac : g = ex5x3 ^ g.v3.val * ex5zGen ^ g.z.val := by
      rw [ex5_x3_pow, ex5_zGen_pow]
      ext <;> simp [ht, hv0, hv1, hv2, ex5_mul_t, ex5_mul_v0, ex5_mul_v1, ex5_mul_v2, ex5_mul_v3,
        ex5_mul_z, ex5Shift, ex5Form]
    rw [hfac]
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ h3 _) (Subgroup.pow_mem _ hz1 _)

private lemma ex5_lcs_4 : lowerCentralSeries (⊤ : Subgroup Ex5) 4 = ex5L4 := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.lowerCentralSeries_succ, ex5_lcs_3]
    exact Subgroup.commutator_le.mpr fun x hx y _ ↦ ex5_commutator_L3 hx
  · have hx3_in : ex5x3 ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 3 := by
      rw [ex5_lcs_3]; exact ⟨rfl, rfl, rfl, rfl⟩
    have hz3 : (⟨0, 0, 0, 0, 0, 3⟩ : Ex5) ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 4 := by
      rw [Subgroup.lowerCentralSeries_succ, ← ex5_comm_x3_x0]
      exact Subgroup.commutator_mem_commutator hx3_in (Subgroup.mem_top _)
    have hz1 : ex5zGen ∈ lowerCentralSeries (⊤ : Subgroup Ex5) 4 := by
      have hpow : (⟨0, 0, 0, 0, 0, 3⟩ : Ex5) ^ 2 = ex5zGen := by
        rw [show (⟨0, 0, 0, 0, 0, 3⟩ : Ex5) = ex5zGen ^ 3 by rw [ex5_zGen_pow]; rfl,
          ← pow_mul, ex5_zGen_pow]
        ext <;> decide
      exact hpow ▸ Subgroup.pow_mem _ hz3 2
    intro g hg
    rcases hg with ⟨ht, hv0, hv1, hv2, hv3⟩
    have hfac : g = ex5zGen ^ g.z.val := by
      rw [ex5_zGen_pow]
      ext <;> simp [ht, hv0, hv1, hv2, hv3]
    rw [hfac]
    exact Subgroup.pow_mem _ hz1 _

private lemma ex5_lcs_5 : lowerCentralSeries (⊤ : Subgroup Ex5) 5 = ⊥ := by
  rw [Subgroup.lowerCentralSeries_succ, ex5_lcs_4, eq_bot_iff]
  exact Subgroup.commutator_le.mpr fun x hx y _ ↦ ex5_commutator_L4 hx

private lemma ex5_isExceptional : IsExceptionalMaximalClassPGroup 5 Ex5 := by
  have hnil : Group.IsNilpotent Ex5 :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨5, ex5_lcs_5⟩
  have hle : Group.nilpotencyClass Ex5 ≤ 5 :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp ex5_lcs_5
  have hnle : ¬ Group.nilpotencyClass Ex5 ≤ 4 := by
    rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le, ex5_lcs_4]
    intro hbot
    have hz : ex5zGen ∈ (⊥ : Subgroup Ex5) := hbot ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hne : ex5zGen ≠ (1 : Ex5) := by
      intro h
      exact absurd (congrArg Ex5.z h) (by decide)
    exact hne (Subgroup.mem_bot.mp hz)
  have hcl : Group.nilpotencyClass Ex5 = 5 := by omega
  have hnot1 : ex5τ ∉ Group.lcsTwoStepCentralizer Ex5 1 := by
    intro hmem
    rw [Group.mem_lcsTwoStepCentralizer_iff, ex5_lcs_1, ex5_lcs_3] at hmem
    have hcomm := hmem ex5x1 ⟨rfl, rfl⟩
    rw [ex5_comm_τ_x1] at hcomm
    exact absurd hcomm.2.2.2 (by decide)
  have hin3 : ex5τ ∈ Group.lcsTwoStepCentralizer Ex5 3 := by
    rw [Group.mem_lcsTwoStepCentralizer_iff, ex5_lcs_3, ex5_lcs_5]
    intro h hh
    rcases hh with ⟨hht, hhv0, hhv1, hhv2⟩
    rw [Subgroup.mem_bot]
    ext
    · simp [commutatorElement_def, ex5_mul_t, ex5_inv_t, ex5_one_t]
    · simp [commutatorElement_def, ex5_mul_v0, ex5_inv_v0, ex5_one_v0]
    · simp [commutatorElement_def, ex5_mul_v1, ex5_mul_t,
        ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_one_v1, hht, hhv0, hhv1]
    · simp only [commutatorElement_def, ex5_mul_v2, ex5_mul_t,
        ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_one_v2, hht, hhv0, hhv1, hhv2]
      apply sub_eq_zero.mp
      calc
        _ = -(5 : ZMod 5) * (ex5τ.t ^ 2 * ex5τ.v0) := by ring
        _ = 0 := by rw [zmod5_five, neg_zero, zero_mul]
    · simp [commutatorElement_def, ex5τ, ex5_mul_v3, ex5_mul_t,
        ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3, ex5_one_v3,
        hht, hhv0, hhv1, hhv2]
    · simp only [commutatorElement_def, ex5τ, ex5_mul_z, ex5_mul_t, ex5_mul_v0, ex5_mul_v1,
        ex5_mul_v2, ex5_mul_v3, ex5_inv_t, ex5_inv_v0, ex5_inv_v1, ex5_inv_v2, ex5_inv_v3,
        ex5_inv_z, ex5_one_z, ex5Shift, ex5Form, hht, hhv0, hhv1, hhv2]
      ring
  refine ⟨6, by omega, natCard_ex5, hcl, 1, 3, by omega, by omega, by omega, by omega, ?_⟩
  intro heq
  exact hnot1 (heq ▸ hin3)

/-- Positive domain-authentic witness: there exists a finite $5$-group of order $5^6$ that is an
exceptional maximal-class $5$-group (having distinct two-step centralizers at $k = 1$ and
$k = 3$). -/
theorem exists_isExceptionalMaximalClassPGroup_five :
    ∃ (G : Type) (_ : Group G),
      IsExceptionalMaximalClassPGroup 5 G ∧ Nat.card G = 5 ^ 6 :=
  ⟨Ex5, inferInstance, ex5_isExceptional, natCard_ex5⟩

end ExceptionalWitness

end
