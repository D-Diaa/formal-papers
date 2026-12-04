module

public import PaperLib.AlgebraicTopology.PersistentHomology.DiagramSpace

/-!
# Opposite-Filtration Inclusion-Exclusion Multiplicities and Planar Diagram Operations

This module develops the linear-algebraic multiplicity calculus of opposite-filtration elder-rule
pairings and canonical operations on `AlgebraicTopology.PlanarDiagramSpace`:

1. **Goursat--Birkhoff rectangle monotonicity and 4-term inclusion-exclusion multiplicities
   (`Submodule.rect_finrank_inf_nonneg`, `Submodule.rect_finrank_inf_mono`,
   `Submodule.rect_finrank_inf_mono_nat`,
   `Submodule.DeathElderPairing.card_pointFamily_ofOppositeFiltration_eq`,
   `Submodule.DeathElderPairing.count_offDiagMultiset_ofOppositeFiltration_eq`)**:
   in any finite-dimensional vector space $Z$ over a division ring $K$, we prove nonnegativity and
   8-subspace rectangle monotonicity of 4-term intersection dimension jumps
   $(\dim(U_2 \cap W_1) - \dim(U_1 \cap W_1)) - (\dim(U_2 \cap W_2) - \dim(U_1 \cap W_2))$, define
   real-threshold subspaces `jumpSubmoduleLE`, `jumpSubmoduleLT`, `jumpSubmoduleGE`,
   `jumpSubmoduleGT` for any discretized opposite filtration
   $(F, t; D, s)$, and prove the exact 4-term inclusion-exclusion multiplicity formula for
   `Nat.card {slot // P.pointFamily slot = (b, d)}` and off-diagonal multiset counts.
2. **Operations on `AlgebraicTopology.PlanarDiagramSpace` (`empty`, `shiftPoint`, `shift`,
   `union`, `lifespanProjection`)**:
   diagonal-parallel translation $(b, d) \mapsto (b + c, d + c)$ as a global isometry, commutative
   and associative multiset disjoint union $X_1 \sqcup X_2$ with $\max$-subadditivity, and the
   $1$-Lipschitz shift-invariant $y$-axis lifespan projection $(b, d) \mapsto (0, d - b)$.

## Main declarations

- `Submodule.rect_finrank_inf_nonneg`, `Submodule.rect_finrank_inf_mono`,
  `Submodule.rect_finrank_inf_mono_nat`: nonnegativity and Goursat--Birkhoff 8-subspace rectangle
  monotonicity of 4-term intersection dimension jumps.
- `Submodule.FiniteFiltration.jumpSubmoduleLE`, `Submodule.FiniteFiltration.jumpSubmoduleLT`,
  `Submodule.jumpSubmoduleGE`, `Submodule.jumpSubmoduleGT`,
  `Submodule.DeathElderPairing.card_pointFamily_mem_rect_ofOppositeFiltration_eq`,
  `Submodule.DeathElderPairing.card_pointFamily_ofOppositeFiltration_eq`,
  `Submodule.DeathElderPairing.count_offDiagMultiset_ofOppositeFiltration_eq`: real-threshold
  jump subspaces and exact 4-term inclusion-exclusion multiplicity formulas.
- `AlgebraicTopology.PlanarDiagramSpace.empty`,
  `AlgebraicTopology.PlanarDiagramSpace.shiftPoint`,
  `AlgebraicTopology.PlanarDiagramSpace.shift`,
  `AlgebraicTopology.PlanarDiagramSpace.shift_shift`,
  `AlgebraicTopology.PlanarDiagramSpace.isometry_shift`,
  `AlgebraicTopology.PlanarDiagramSpace.union`,
  `AlgebraicTopology.PlanarDiagramSpace.dist_union_le_max`,
  `AlgebraicTopology.PlanarDiagramSpace.lifespanProjection`,
  `AlgebraicTopology.PlanarDiagramSpace.lipschitzWith_one_lifespanProjection`,
  `AlgebraicTopology.PlanarDiagramSpace.lifespanProjection_shift`: canonical operations on
  $\mathcal{D}_1$, their metric, algebraic, and Lipschitz laws, together with the non-vacuity
  witness `exists_planarDiagramSpace_shift_ne_empty_and_lifespanProjection` in namespace
  `AlgebraicTopology.PlanarDiagramSpace`.
-/

@[expose] public section

namespace Submodule

/-! ### Part A: Goursat--Birkhoff rectangle monotonicity and inclusion-exclusion multiplicities -/

section GoursatBirkhoff

variable {K Z : Type*} [DivisionRing K] [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]

private theorem rect_finrank_inf_eq_sub_sup {A B C D : Submodule K Z} (hAB : A ≤ B) (hCD : C ≤ D) :
    ((Module.finrank K ↥(B ⊓ D) : ℤ) - Module.finrank K ↥(A ⊓ D)) -
      ((Module.finrank K ↥(B ⊓ C) : ℤ) - Module.finrank K ↥(A ⊓ C)) =
    (Module.finrank K ↥(B ⊓ D) : ℤ) - Module.finrank K ↥((A ⊓ D) ⊔ (B ⊓ C)) := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ D) (B ⊓ C)
  have hinf : (A ⊓ D) ⊓ (B ⊓ C) = A ⊓ C := by
    rw [inf_inf_inf_comm, inf_eq_left.mpr hAB, inf_eq_right.mpr hCD]
  rw [hinf] at hmod
  omega

/-- Nonnegativity of the 4-term inclusion-exclusion intersection jump for nested subspaces
$U_1 \le U_2$ and $W_2 \le W_1$ of a finite-dimensional vector space $Z$ over a division ring
$K$. -/
theorem rect_finrank_inf_nonneg {U₁ U₂ W₂ W₁ : Submodule K Z}
    (hU : U₁ ≤ U₂) (hW : W₂ ≤ W₁) :
    0 ≤ ((Module.finrank K ↥(U₂ ⊓ W₁) : ℤ) - Module.finrank K ↥(U₁ ⊓ W₁)) -
      ((Module.finrank K ↥(U₂ ⊓ W₂) : ℤ) - Module.finrank K ↥(U₁ ⊓ W₂)) := by
  rw [rect_finrank_inf_eq_sub_sup hU hW]
  have hle := Submodule.finrank_mono (sup_le (inf_le_inf_right W₁ hU) (inf_le_inf_left U₂ hW))
  omega

/-- **Goursat--Birkhoff 8-Subspace Rectangle Monotonicity (`ℤ`-valued)**:
for nested subspaces $U'_1 \le U_1 \le U_2 \le U'_2$ and $W'_2 \le W_2 \le W_1 \le W'_1$ in a
finite-dimensional vector space $Z$ over a division ring $K$, the 4-term inclusion-exclusion
dimension jump on the inner rectangle is bounded above by that on the outer rectangle. -/
theorem rect_finrank_inf_mono {U₁' U₁ U₂ U₂' W₂' W₂ W₁ W₁' : Submodule K Z}
    (hU₁' : U₁' ≤ U₁) (hU : U₁ ≤ U₂) (hU₂' : U₂ ≤ U₂')
    (hW₂' : W₂' ≤ W₂) (hW : W₂ ≤ W₁) (hW₁' : W₁ ≤ W₁') :
    ((Module.finrank K ↥(U₂ ⊓ W₁) : ℤ) - Module.finrank K ↥(U₁ ⊓ W₁)) -
      ((Module.finrank K ↥(U₂ ⊓ W₂) : ℤ) - Module.finrank K ↥(U₁ ⊓ W₂)) ≤
    ((Module.finrank K ↥(U₂' ⊓ W₁') : ℤ) - Module.finrank K ↥(U₁' ⊓ W₁')) -
      ((Module.finrank K ↥(U₂' ⊓ W₂') : ℤ) - Module.finrank K ↥(U₁' ⊓ W₂')) := by
  rw [rect_finrank_inf_eq_sub_sup hU hW,
    rect_finrank_inf_eq_sub_sup ((hU₁'.trans hU).trans hU₂') ((hW₂'.trans hW).trans hW₁')]
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq
    (U₂ ⊓ W₁) ((U₁' ⊓ W₁') ⊔ (U₂' ⊓ W₂'))
  have hsup_le : (U₂ ⊓ W₁) ⊔ ((U₁' ⊓ W₁') ⊔ (U₂' ⊓ W₂')) ≤ U₂' ⊓ W₁' :=
    sup_le (inf_le_inf hU₂' hW₁')
      (sup_le (inf_le_inf_right W₁' ((hU₁'.trans hU).trans hU₂'))
        (inf_le_inf_left U₂' ((hW₂'.trans hW).trans hW₁')))
  have hinf_le : (U₂ ⊓ W₁) ⊓ ((U₁' ⊓ W₁') ⊔ (U₂' ⊓ W₂')) ≤ (U₁ ⊓ W₁) ⊔ (U₂ ⊓ W₂) := by
    intro x ⟨⟨hxU₂, hxW₁⟩, hxN'⟩
    rcases Submodule.mem_sup.mp hxN' with ⟨y, ⟨hyU₁', _⟩, z, ⟨_, hzW₂'⟩, rfl⟩
    have hyU₁ : y ∈ U₁ := hU₁' hyU₁'
    have hzW₂ : z ∈ W₂ := hW₂' hzW₂'
    have hzU₂ : z ∈ U₂ := by simpa using U₂.sub_mem hxU₂ (hU hyU₁)
    have hyW₁ : y ∈ W₁ := by simpa using W₁.sub_mem hxW₁ (hW hzW₂)
    exact Submodule.add_mem_sup ⟨hyU₁, hyW₁⟩ ⟨hzU₂, hzW₂⟩
  have hd_sup := Submodule.finrank_mono hsup_le
  have hd_inf := Submodule.finrank_mono hinf_le
  omega

/-- **Goursat--Birkhoff 8-Subspace Rectangle Monotonicity (`ℕ`-valued)**:
natural-number counterpart of `Submodule.rect_finrank_inf_mono` for nested subspaces
$U'_1 \le U_1 \le U_2 \le U'_2$ and $W'_2 \le W_2 \le W_1 \le W'_1$. -/
theorem rect_finrank_inf_mono_nat {U₁' U₁ U₂ U₂' W₂' W₂ W₁ W₁' : Submodule K Z}
    (hU₁' : U₁' ≤ U₁) (hU : U₁ ≤ U₂) (hU₂' : U₂ ≤ U₂')
    (hW₂' : W₂' ≤ W₂) (hW : W₂ ≤ W₁) (hW₁' : W₁ ≤ W₁') :
    (Module.finrank K ↥(U₂ ⊓ W₁) - Module.finrank K ↥(U₁ ⊓ W₁)) -
      (Module.finrank K ↥(U₂ ⊓ W₂) - Module.finrank K ↥(U₁ ⊓ W₂)) ≤
    (Module.finrank K ↥(U₂' ⊓ W₁') - Module.finrank K ↥(U₁' ⊓ W₁')) -
      (Module.finrank K ↥(U₂' ⊓ W₂') - Module.finrank K ↥(U₁' ⊓ W₂')) := by
  have hz := rect_finrank_inf_mono hU₁' hU hU₂' hW₂' hW hW₁'
  have hnn := rect_finrank_inf_nonneg hU hW
  have hnn' := rect_finrank_inf_nonneg ((hU₁'.trans hU).trans hU₂') ((hW₂'.trans hW).trans hW₁')
  have h1 := Submodule.finrank_mono (inf_le_inf_right W₁ hU)
  have h2 := Submodule.finrank_mono (inf_le_inf_right W₂ hU)
  have h1' := Submodule.finrank_mono (inf_le_inf_right W₁' ((hU₁'.trans hU).trans hU₂'))
  have h2' := Submodule.finrank_mono (inf_le_inf_right W₂' ((hU₁'.trans hU).trans hU₂'))
  omega

end GoursatBirkhoff

section RealThresholdSubspaces

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {m n : ℕ}

/-- Real-threshold closed upward jump subspace
$U_{\le}(F, t, d) = \bigsqcup_{i : t(i) \le d} F(i + 1)$ of a finite submodule filtration $F$
with monotone step thresholds $t : \mathrm{Fin}\,m \to_{\mathrm{o}} \mathbb{R}$. -/
def FiniteFiltration.jumpSubmoduleLE (F : FiniteFiltration R M m) (t : Fin m →o ℝ) (d : ℝ) :
    Submodule R M :=
  ⨆ (i : Fin m) (_ : t i ≤ d), F i.succ

/-- Definitional expansion of `FiniteFiltration.jumpSubmoduleLE` as the supremum of `F (i + 1)`
over all steps `i` with `t i ≤ d`. -/
theorem FiniteFiltration.jumpSubmoduleLE_def (F : FiniteFiltration R M m) (t : Fin m →o ℝ) (d : ℝ) :
    F.jumpSubmoduleLE t d = ⨆ (i : Fin m) (_ : t i ≤ d), F i.succ := rfl

/-- Real-threshold strict upward jump subspace
$U_{<}(F, t, d) = \bigsqcup_{i : t(i) < d} F(i + 1)$ of a finite submodule filtration $F$
with monotone step thresholds $t : \mathrm{Fin}\,m \to_{\mathrm{o}} \mathbb{R}$. -/
def FiniteFiltration.jumpSubmoduleLT (F : FiniteFiltration R M m) (t : Fin m →o ℝ) (d : ℝ) :
    Submodule R M :=
  ⨆ (i : Fin m) (_ : t i < d), F i.succ

/-- Definitional expansion of `FiniteFiltration.jumpSubmoduleLT` as the supremum of `F (i + 1)`
over all steps `i` with `t i < d`. -/
theorem FiniteFiltration.jumpSubmoduleLT_def (F : FiniteFiltration R M m) (t : Fin m →o ℝ) (d : ℝ) :
    F.jumpSubmoduleLT t d = ⨆ (i : Fin m) (_ : t i < d), F i.succ := rfl

/-- Inclusion $U_{<}(F, t, d) \le U_{\le}(F, t, d)$ at every real threshold $d$. -/
theorem FiniteFiltration.jumpSubmoduleLT_le_jumpSubmoduleLE
    (F : FiniteFiltration R M m) (t : Fin m →o ℝ) (d : ℝ) :
    F.jumpSubmoduleLT t d ≤ F.jumpSubmoduleLE t d :=
  iSup₂_le fun i hi ↦ le_iSup₂_of_le i hi.le le_rfl

/-- Real-threshold closed downward jump subspace
$W_{\ge}(D, s, b) = \bigsqcup_{q : b \le s(q)} D(q)$ of an indexed submodule family
$D : \mathrm{Fin}(n + 1) \to \mathrm{Submodule}\,R\,M$ with monotone thresholds
$s : \mathrm{Fin}(n + 1) \to_{\mathrm{o}} \mathbb{R}$. -/
def jumpSubmoduleGE (D : Fin (n + 1) → Submodule R M) (s : Fin (n + 1) →o ℝ) (b : ℝ) :
    Submodule R M :=
  ⨆ (q : Fin (n + 1)) (_ : b ≤ s q), D q

/-- Definitional expansion of `jumpSubmoduleGE` as the supremum of `D q` over all indices `q`
with `b ≤ s q`. -/
theorem jumpSubmoduleGE_def (D : Fin (n + 1) → Submodule R M) (s : Fin (n + 1) →o ℝ) (b : ℝ) :
    jumpSubmoduleGE D s b = ⨆ (q : Fin (n + 1)) (_ : b ≤ s q), D q := rfl

/-- Real-threshold strict downward jump subspace
$W_{>}(D, s, b) = \bigsqcup_{q : b < s(q)} D(q)$ of an indexed submodule family
$D : \mathrm{Fin}(n + 1) \to \mathrm{Submodule}\,R\,M$ with monotone thresholds
$s : \mathrm{Fin}(n + 1) \to_{\mathrm{o}} \mathbb{R}$. -/
def jumpSubmoduleGT (D : Fin (n + 1) → Submodule R M) (s : Fin (n + 1) →o ℝ) (b : ℝ) :
    Submodule R M :=
  ⨆ (q : Fin (n + 1)) (_ : b < s q), D q

/-- Definitional expansion of `jumpSubmoduleGT` as the supremum of `D q` over all indices `q`
with `b < s q`. -/
theorem jumpSubmoduleGT_def (D : Fin (n + 1) → Submodule R M) (s : Fin (n + 1) →o ℝ) (b : ℝ) :
    jumpSubmoduleGT D s b = ⨆ (q : Fin (n + 1)) (_ : b < s q), D q := rfl

/-- Inclusion $W_{>}(D, s, b) \le W_{\ge}(D, s, b)$ at every real threshold $b$. -/
theorem jumpSubmoduleGT_le_jumpSubmoduleGE
    (D : Fin (n + 1) → Submodule R M) (s : Fin (n + 1) →o ℝ) (b : ℝ) :
    jumpSubmoduleGT D s b ≤ jumpSubmoduleGE D s b :=
  iSup₂_le fun q hq ↦ le_iSup₂_of_le q hq.le le_rfl

end RealThresholdSubspaces

section OppositeFiltrationMultiplicity

variable {K Z : Type*} [DivisionRing K] [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
  {m n : ℕ}

private theorem sum_stepMultiplicity_lt_eq_finrank (F : FiniteFiltration K Z m) (k : Fin (m + 1)) :
    ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i ↦ i.castSucc < k), F.stepMultiplicity i =
      Module.finrank K (F k) := by
  induction k using Fin.induction with
  | zero =>
    have hemp : (Finset.univ : Finset (Fin m)).filter (fun i ↦ i.castSucc < 0) = ∅ := by
      ext i; simp
    rw [hemp, Finset.sum_empty, F.apply_zero, finrank_bot]
  | succ j ih =>
    have hset : ((Finset.univ : Finset (Fin m)).filter (fun i ↦ i.castSucc < j.succ)) =
        insert j ((Finset.univ : Finset (Fin m)).filter (fun i ↦ i.castSucc < j.castSucc)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      omega
    have hnot : j ∉ (Finset.univ : Finset (Fin m)).filter (fun i ↦ i.castSucc < j.castSucc) := by
      simp
    rw [hset, Finset.sum_insert hnot, ih]
    have hle := F.finrank_castSucc_le_succ j
    rw [FiniteFiltration.stepMultiplicity_def]
    omega

private theorem sum_stepMultiplicity_restrict_downward
    (F : FiniteFiltration K Z m) {P : Fin m → Prop} [DecidablePred P]
    (hP_down : ∀ {i j : Fin m}, i ≤ j → P j → P i) (Y : Submodule K Z) :
    ∑ i ∈ (Finset.univ : Finset (Fin m)).filter P, (F.restrict Y).stepMultiplicity i =
      Module.finrank K ↥((⨆ (i : Fin m) (_ : P i), F i.succ) ⊓ Y) := by
  let S : Finset (Fin m) := Finset.univ.filter P
  change ∑ i ∈ S, (F.restrict Y).stepMultiplicity i = _
  by_cases hne : S.Nonempty
  · let i₁ := S.max' hne
    have hi₁ : P i₁ := (Finset.mem_filter.mp (S.max'_mem hne)).2
    have hS_eq : S = Finset.univ.filter (fun i ↦ i.castSucc < i₁.succ) := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
        Fin.val_castSucc, Fin.val_succ, Nat.lt_succ_iff]
      exact ⟨fun hj ↦ Fin.le_def.mp (S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)),
        fun hj ↦ hP_down (Fin.le_def.mpr hj) hi₁⟩
    have hU_eq : (⨆ (i : Fin m) (_ : P i), F i.succ) = F i₁.succ :=
      le_antisymm
        (iSup₂_le fun i hi ↦ F.mono (Fin.succ_le_succ_iff.mpr
          (S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))))
        (le_iSup₂_of_le i₁ hi₁ le_rfl)
    rw [hS_eq, sum_stepMultiplicity_lt_eq_finrank (F.restrict Y) i₁.succ,
      FiniteFiltration.restrict_apply, ← Submodule.finrank_map_subtype_eq,
      Submodule.map_comap_subtype, inf_comm, hU_eq]
  · have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hU_bot : (⨆ (i : Fin m) (_ : P i), F i.succ) = ⊥ := by
      rw [eq_bot_iff]
      exact iSup₂_le fun i hi ↦
        False.elim (hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    rw [hemp, Finset.sum_empty, hU_bot, bot_inf_eq, finrank_bot]

private theorem card_oppositePartnerIndex_upward
    (F : FiniteFiltration K Z m)
    (D : Fin (n + 1) → Submodule K Z) (hD0 : D 0 = ⊤) (hD : Antitone D)
    {Q : Fin (n + 1) → Prop} [DecidablePred Q]
    (hQ_up : ∀ {q₁ q₂ : Fin (n + 1)}, Q q₁ → q₁ ≤ q₂ → Q q₂)
    (i : Fin m) :
    ((Finset.univ : Finset (Fin (F.stepMultiplicity i))).filter fun r ↦
        Q (F.oppositePartnerIndex D hD0 ⟨i, r⟩)).card =
      (F.restrict (⨆ (q : Fin (n + 1)) (_ : Q q), D q)).stepMultiplicity i := by
  let W : Submodule K Z := ⨆ (q : Fin (n + 1)) (_ : Q q), D q
  let T : Finset (Fin (n + 1)) := Finset.univ.filter Q
  have hiff : ∀ r : Fin (F.stepMultiplicity i),
      Q (F.oppositePartnerIndex D hD0 ⟨i, r⟩) ↔ (r : ℕ) < (F.restrict W).stepMultiplicity i := by
    intro r
    constructor
    · intro hQr
      let q := F.oppositePartnerIndex D hD0 ⟨i, r⟩
      have hsub : D q ≤ W := le_iSup₂_of_le q hQr le_rfl
      exact (F.lt_stepMultiplicity_restrict_oppositePartnerIndex D hD0 ⟨i, r⟩).trans_le
        (F.stepMultiplicity_restrict_mono hsub i)
    · intro hlt
      by_cases hne : T.Nonempty
      · let q₀ := T.min' hne
        have hQq₀ : Q q₀ := (Finset.mem_filter.mp (T.min'_mem hne)).2
        have hW_le : W ≤ D q₀ :=
          iSup₂_le fun q hq ↦ hD (T.min'_le q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩))
        have hlt_q₀ : (r : ℕ) < (F.restrict (D q₀)).stepMultiplicity i :=
          hlt.trans_le (F.stepMultiplicity_restrict_mono hW_le i)
        exact hQ_up hQq₀ ((F.lt_stepMultiplicity_restrict_iff D hD0 hD ⟨i, r⟩ q₀).mp hlt_q₀)
      · have hW_bot : W = ⊥ := by
          rw [eq_bot_iff]
          exact iSup₂_le fun q hq ↦
            False.elim (hne ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩⟩)
        rw [hW_bot, FiniteFiltration.stepMultiplicity_restrict_bot] at hlt
        exact False.elim (Nat.not_lt_zero _ hlt)
  have hcongr :
      ((Finset.univ : Finset (Fin (F.stepMultiplicity i))).filter
          fun r : Fin (F.stepMultiplicity i) ↦ Q (F.oppositePartnerIndex D hD0 ⟨i, r⟩)) =
        ((Finset.univ : Finset (Fin (F.stepMultiplicity i))).filter
          fun r : Fin (F.stepMultiplicity i) ↦ (r : ℕ) < (F.restrict W).stepMultiplicity i) := by
    ext r; simp [hiff r]
  rw [hcongr, Fin.card_filter_val_lt, Nat.min_eq_right (F.stepMultiplicity_restrict_le W i)]

/-- **2D Rectangle Multiplicity Formula for `Submodule.DeathElderPairing.ofOppositeFiltration`**:
for any finite filtration $F$ with monotone thresholds $t : \mathrm{Fin}\,m \to_{\mathrm{o}}
\mathbb{R}$, antitone family $D : \mathrm{Fin}(n + 1) \to \mathrm{Submodule}\,K\,Z$ starting at
$D(0) = \top$ with monotone thresholds $s : \mathrm{Fin}(n + 1) \to_{\mathrm{o}} \mathbb{R}$, and
bounds $b_1 \le b_2$, $d_1 \le d_2$, the number of slots in $[b_1, b_2] \times [d_1, d_2]$ equals
the 4-term intersection dimension jump across $(U_{< d_1}, U_{\le d_2}; W_{> b_2}, W_{\ge b_1})$. -/
theorem DeathElderPairing.card_pointFamily_mem_rect_ofOppositeFiltration_eq
    (F : FiniteFiltration K Z m) (t : Fin m →o ℝ)
    (D : Fin (n + 1) → Submodule K Z) (hD0 : D 0 = ⊤) (hD : Antitone D)
    (s : Fin (n + 1) →o ℝ)
    (hcompat : ∀ (i : Fin m) (q : Fin (n + 1)),
      0 < (F.restrict (D q)).stepMultiplicity i → s q ≤ t i)
    {b₁ b₂ d₁ d₂ : ℝ} (hb : b₁ ≤ b₂) (hd : d₁ ≤ d₂) :
    let P := DeathElderPairing.ofOppositeFiltration F t D hD0 s hcompat
    Nat.card {slot : P.filtration.StepSlot //
        b₁ ≤ (P.pointFamily slot).1 ∧ (P.pointFamily slot).1 ≤ b₂ ∧
        d₁ ≤ (P.pointFamily slot).2 ∧ (P.pointFamily slot).2 ≤ d₂} =
      (Module.finrank K ↥(F.jumpSubmoduleLE t d₂ ⊓ jumpSubmoduleGE D s b₁) -
        Module.finrank K ↥(F.jumpSubmoduleLT t d₁ ⊓ jumpSubmoduleGE D s b₁)) -
      (Module.finrank K ↥(F.jumpSubmoduleLE t d₂ ⊓ jumpSubmoduleGT D s b₂) -
        Module.finrank K ↥(F.jumpSubmoduleLT t d₁ ⊓ jumpSubmoduleGT D s b₂)) := by
  classical
  intro P
  let W₁ := jumpSubmoduleGE D s b₁
  let W₂ := jumpSubmoduleGT D s b₂
  have hW₂₁ : W₂ ≤ W₁ := iSup₂_le fun q hq ↦ le_iSup₂_of_le q (hb.trans hq.le) le_rfl
  have hP_eq : P = DeathElderPairing.ofOppositeFiltration F t D hD0 s hcompat := rfl
  change Nat.card {slot : F.StepSlot //
      b₁ ≤ ((DeathElderPairing.ofOppositeFiltration F t D hD0 s hcompat).pointFamily slot).1 ∧
      ((DeathElderPairing.ofOppositeFiltration F t D hD0 s hcompat).pointFamily slot).1 ≤ b₂ ∧
      d₁ ≤ ((DeathElderPairing.ofOppositeFiltration F t D hD0 s hcompat).pointFamily slot).2 ∧
      ((DeathElderPairing.ofOppositeFiltration F t D hD0 s hcompat).pointFamily slot).2 ≤ d₂} = _
  rw [Nat.subtype_card
    ((Finset.univ : Finset F.StepSlot).filter fun slot : F.StepSlot ↦
      b₁ ≤ ((DeathElderPairing.ofOppositeFiltration F t D hD0 s hcompat).pointFamily slot).1 ∧
      ((DeathElderPairing.ofOppositeFiltration F t D hD0 s hcompat).pointFamily slot).1 ≤ b₂ ∧
      d₁ ≤ ((DeathElderPairing.ofOppositeFiltration F t D hD0 s hcompat).pointFamily slot).2 ∧
      ((DeathElderPairing.ofOppositeFiltration F t D hD0 s hcompat).pointFamily slot).2 ≤ d₂)
    (fun slot ↦ by simp)]
  have hstep_b : ∀ i : Fin m,
      ((Finset.univ : Finset (Fin (F.stepMultiplicity i))).filter fun r ↦
        b₁ ≤ s (F.oppositePartnerIndex D hD0 ⟨i, r⟩) ∧
          s (F.oppositePartnerIndex D hD0 ⟨i, r⟩) ≤ b₂).card =
      (F.restrict W₁).stepMultiplicity i - (F.restrict W₂).stepMultiplicity i := by
    intro i
    let A := Finset.univ.filter fun r : Fin (F.stepMultiplicity i) ↦
      b₁ ≤ s (F.oppositePartnerIndex D hD0 ⟨i, r⟩)
    let B := Finset.univ.filter fun r : Fin (F.stepMultiplicity i) ↦
      b₂ < s (F.oppositePartnerIndex D hD0 ⟨i, r⟩)
    have hBA : B ⊆ A := fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ r,
      hb.trans (Finset.mem_filter.mp hr).2.le⟩
    have hsdiff : (Finset.univ.filter fun r : Fin (F.stepMultiplicity i) ↦
        b₁ ≤ s (F.oppositePartnerIndex D hD0 ⟨i, r⟩) ∧
          s (F.oppositePartnerIndex D hD0 ⟨i, r⟩) ≤ b₂) = A \ B := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, A, B, not_lt]
    have hA_card : A.card = (F.restrict W₁).stepMultiplicity i :=
      card_oppositePartnerIndex_upward F D hD0 hD (Q := fun q ↦ b₁ ≤ s q)
        (fun h1 h2 ↦ h1.trans (s.monotone h2)) i
    have hB_card : B.card = (F.restrict W₂).stepMultiplicity i :=
      card_oppositePartnerIndex_upward F D hD0 hD (Q := fun q ↦ b₂ < s q)
        (fun h1 h2 ↦ h1.trans_le (s.monotone h2)) i
    rw [hsdiff, Finset.card_sdiff_of_subset hBA, hA_card, hB_card]
  have hsig :
      ((Finset.univ : Finset F.StepSlot).filter fun slot : F.StepSlot ↦
        b₁ ≤ ((DeathElderPairing.ofOppositeFiltration F t D hD0 s hcompat).pointFamily slot).1 ∧
        ((DeathElderPairing.ofOppositeFiltration F t D hD0 s hcompat).pointFamily slot).1 ≤ b₂ ∧
        d₁ ≤ ((DeathElderPairing.ofOppositeFiltration F t D hD0 s hcompat).pointFamily slot).2 ∧
        ((DeathElderPairing.ofOppositeFiltration F t D hD0 s hcompat).pointFamily slot).2 ≤
          d₂).card =
      ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i ↦ d₁ ≤ t i ∧ t i ≤ d₂),
        ((F.restrict W₁).stepMultiplicity i - (F.restrict W₂).stepMultiplicity i) := by
    have heq_s :
        ((Finset.univ : Finset F.StepSlot).filter fun slot : F.StepSlot ↦
          b₁ ≤ ((DeathElderPairing.ofOppositeFiltration F t D hD0 s hcompat).pointFamily slot).1 ∧
          ((DeathElderPairing.ofOppositeFiltration F t D hD0 s hcompat).pointFamily slot).1 ≤ b₂ ∧
          d₁ ≤ ((DeathElderPairing.ofOppositeFiltration F t D hD0 s hcompat).pointFamily slot).2 ∧
          ((DeathElderPairing.ofOppositeFiltration F t D hD0 s hcompat).pointFamily slot).2 ≤ d₂) =
        ((Finset.univ : Finset (Fin m)).filter (fun i ↦ d₁ ≤ t i ∧ t i ≤ d₂)).sigma fun i ↦
          (Finset.univ : Finset (Fin (F.stepMultiplicity i))).filter fun r ↦
            b₁ ≤ s (F.oppositePartnerIndex D hD0 ⟨i, r⟩) ∧
              s (F.oppositePartnerIndex D hD0 ⟨i, r⟩) ≤ b₂ := by
      ext ⟨i, r⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h3, h4⟩, h1, h2⟩,
        fun ⟨⟨h3, h4⟩, h1, h2⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
    rw [heq_s, Finset.card_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ hstep_b i
  rw [hsig]
  have htelY : ∀ Y : Submodule K Z,
      ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i ↦ d₁ ≤ t i ∧ t i ≤ d₂),
          (F.restrict Y).stepMultiplicity i =
        Module.finrank K ↥(F.jumpSubmoduleLE t d₂ ⊓ Y) -
          Module.finrank K ↥(F.jumpSubmoduleLT t d₁ ⊓ Y) := by
    intro Y
    let S_le := (Finset.univ : Finset (Fin m)).filter (fun i ↦ t i ≤ d₂)
    let S_lt := (Finset.univ : Finset (Fin m)).filter (fun i ↦ t i < d₁)
    have hsubS : S_lt ⊆ S_le := fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      ((Finset.mem_filter.mp hi).2.trans_le hd).le⟩
    have hsdiffS : (Finset.univ.filter fun i : Fin m ↦ d₁ ≤ t i ∧ t i ≤ d₂) = S_le \ S_lt := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, S_le, S_lt,
        not_lt, and_comm]
    have hsum_le : ∑ i ∈ S_le, (F.restrict Y).stepMultiplicity i =
        Module.finrank K ↥(F.jumpSubmoduleLE t d₂ ⊓ Y) :=
      sum_stepMultiplicity_restrict_downward F (fun h1 h2 ↦ (t.monotone h1).trans h2) Y
    have hsum_lt : ∑ i ∈ S_lt, (F.restrict Y).stepMultiplicity i =
        Module.finrank K ↥(F.jumpSubmoduleLT t d₁ ⊓ Y) :=
      sum_stepMultiplicity_restrict_downward F (fun h1 h2 ↦ (t.monotone h1).trans_lt h2) Y
    have hsplit : ∑ i ∈ S_le, (F.restrict Y).stepMultiplicity i =
        (∑ i ∈ S_le \ S_lt, (F.restrict Y).stepMultiplicity i) +
          ∑ i ∈ S_lt, (F.restrict Y).stepMultiplicity i := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsubS]
    rw [hsdiffS]
    omega
  let I := (Finset.univ : Finset (Fin m)).filter (fun i ↦ d₁ ≤ t i ∧ t i ≤ d₂)
  change ∑ i ∈ I, ((F.restrict W₁).stepMultiplicity i - (F.restrict W₂).stepMultiplicity i) = _
  have hsum_sub :
      ∑ i ∈ I, ((F.restrict W₁).stepMultiplicity i - (F.restrict W₂).stepMultiplicity i) =
        (∑ i ∈ I, (F.restrict W₁).stepMultiplicity i) -
          ∑ i ∈ I, (F.restrict W₂).stepMultiplicity i := by
    have hadd :
        (∑ i ∈ I, ((F.restrict W₁).stepMultiplicity i - (F.restrict W₂).stepMultiplicity i)) +
          ∑ i ∈ I, (F.restrict W₂).stepMultiplicity i =
        ∑ i ∈ I, (F.restrict W₁).stepMultiplicity i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦
        Nat.sub_add_cancel (F.stepMultiplicity_restrict_mono hW₂₁ i)
    omega
  rw [hsum_sub, htelY W₁, htelY W₂]

/-- **Exact 4-Term Inclusion-Exclusion Multiplicity Formula for `ofOppositeFiltration`**:
for any finite filtration $F$ on a finite-dimensional vector space $Z$ over a division ring $K$
with monotone step thresholds $t : \mathrm{Fin}\,m \to_{\mathrm{o}} \mathbb{R}$, antitone family
$D : \mathrm{Fin}(n + 1) \to \mathrm{Submodule}\,K\,Z$ with $D(0) = \top$ and monotone thresholds
$s : \mathrm{Fin}(n + 1) \to_{\mathrm{o}} \mathbb{R}$, and any $(b, d) \in \mathbb{R}^2$,
the cardinality of `{slot : F.StepSlot // P.pointFamily slot = (b, d)}` equals
$(\dim_K(U_{\le d} \cap W_{\ge b}) - \dim_K(U_{< d} \cap W_{\ge b})) -
(\dim_K(U_{\le d} \cap W_{> b}) - \dim_K(U_{< d} \cap W_{> b}))$. -/
theorem DeathElderPairing.card_pointFamily_ofOppositeFiltration_eq
    (F : FiniteFiltration K Z m) (t : Fin m →o ℝ)
    (D : Fin (n + 1) → Submodule K Z) (hD0 : D 0 = ⊤) (hD : Antitone D)
    (s : Fin (n + 1) →o ℝ)
    (hcompat : ∀ (i : Fin m) (q : Fin (n + 1)),
      0 < (F.restrict (D q)).stepMultiplicity i → s q ≤ t i)
    (b d : ℝ) :
    let P := DeathElderPairing.ofOppositeFiltration F t D hD0 s hcompat
    Nat.card {slot : P.filtration.StepSlot // P.pointFamily slot = (b, d)} =
      (Module.finrank K ↥(F.jumpSubmoduleLE t d ⊓ jumpSubmoduleGE D s b) -
        Module.finrank K ↥(F.jumpSubmoduleLT t d ⊓ jumpSubmoduleGE D s b)) -
      (Module.finrank K ↥(F.jumpSubmoduleLE t d ⊓ jumpSubmoduleGT D s b) -
        Module.finrank K ↥(F.jumpSubmoduleLT t d ⊓ jumpSubmoduleGT D s b)) := by
  intro P
  rw [← DeathElderPairing.card_pointFamily_mem_rect_ofOppositeFiltration_eq F t D hD0 hD s hcompat
    (le_refl b) (le_refl d)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun slot ↦ ?_)
  rw [Prod.ext_iff]
  exact ⟨fun ⟨hb_eq, hd_eq⟩ ↦ ⟨hb_eq.symm.le, hb_eq.le, hd_eq.symm.le, hd_eq.le⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨le_antisymm h2 h1, le_antisymm h4 h3⟩⟩

/-- **Off-Diagonal Multiset Multiplicity Formula for `ofOppositeFiltration`**:
for any off-diagonal point $(b, d) \in \mathbb{R}^2$ ($b \neq d$), its multiplicity in
`AlgebraicTopology.offDiagMultiset P.pointFamily` equals the 4-term inclusion-exclusion dimension
jump across $(U_{< d}, U_{\le d}; W_{> b}, W_{\ge b})$. -/
theorem DeathElderPairing.count_offDiagMultiset_ofOppositeFiltration_eq
    [DecidableEq (ℝ × ℝ)]
    (F : FiniteFiltration K Z m) (t : Fin m →o ℝ)
    (D : Fin (n + 1) → Submodule K Z) (hD0 : D 0 = ⊤) (hD : Antitone D)
    (s : Fin (n + 1) →o ℝ)
    (hcompat : ∀ (i : Fin m) (q : Fin (n + 1)),
      0 < (F.restrict (D q)).stepMultiplicity i → s q ≤ t i)
    {b d : ℝ} (hbd : b ≠ d) :
    let P := DeathElderPairing.ofOppositeFiltration F t D hD0 s hcompat
    Multiset.count (b, d) (AlgebraicTopology.offDiagMultiset P.pointFamily) =
      (Module.finrank K ↥(F.jumpSubmoduleLE t d ⊓ jumpSubmoduleGE D s b) -
        Module.finrank K ↥(F.jumpSubmoduleLT t d ⊓ jumpSubmoduleGE D s b)) -
      (Module.finrank K ↥(F.jumpSubmoduleLE t d ⊓ jumpSubmoduleGT D s b) -
        Module.finrank K ↥(F.jumpSubmoduleLT t d ⊓ jumpSubmoduleGT D s b)) := by
  classical
  intro P
  rw [AlgebraicTopology.offDiagMultiset_def, Multiset.count_filter, ite_eq_left hbd,
    Multiset.count_map]
  have hcard :
      Multiset.card
          (Finset.univ.val.filter fun a : P.filtration.StepSlot ↦ (b, d) = P.pointFamily a) =
        Nat.card {slot : P.filtration.StepSlot // P.pointFamily slot = (b, d)} := by
    rw [Nat.subtype_card
      (Finset.univ.filter fun slot : P.filtration.StepSlot ↦ P.pointFamily slot = (b, d))
      (fun slot ↦ by simp)]
    exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)
  rw [hcard]
  exact DeathElderPairing.card_pointFamily_ofOppositeFiltration_eq F t D hD0 hD s hcompat b d

end OppositeFiltrationMultiplicity

end Submodule

namespace AlgebraicTopology

namespace PlanarDiagramSpace

/-! ### Part B.1: Canonical operations on `PlanarDiagramSpace` -/

/-- Empty persistence diagram $[\emptyset] \in \mathcal{D}_1$. -/
noncomputable def empty : PlanarDiagramSpace :=
  ofFamily (isEmptyElim : Fin 0 → ℝ × ℝ)

/-- Definitional expansion of `empty` as the diagram represented by the empty `Fin 0` family. -/
theorem empty_def : empty = ofFamily (isEmptyElim : Fin 0 → ℝ × ℝ) := rfl

/-- The off-diagonal multiset of `empty` is zero. -/
@[simp, grind =]
theorem offDiagMultiset_empty : offDiagMultiset empty = 0 := by
  rw [empty_def, offDiagMultiset_ofFamily, AlgebraicTopology.offDiagMultiset_of_isEmpty]

/-- Any planar point family indexed by an empty finite type represents `empty`. -/
@[simp, grind =]
theorem ofFamily_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (D : ι → ℝ × ℝ) :
    ofFamily D = empty := by
  apply offDiagMultiset_injective
  rw [offDiagMultiset_ofFamily, AlgebraicTopology.offDiagMultiset_of_isEmpty, offDiagMultiset_empty]

/-- Diagonal-parallel translation $(b, d) \mapsto (b + c, d + c)$ of a planar point by
$c \in \mathbb{R}$. -/
def shiftPoint (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + c, p.2 + c)

/-- Definitional expansion of `shiftPoint c p` as `(p.1 + c, p.2 + c)`. -/
theorem shiftPoint_def (c : ℝ) (p : ℝ × ℝ) : shiftPoint c p = (p.1 + c, p.2 + c) := rfl

/-- First coordinate of `shiftPoint c p` is `p.1 + c`. -/
@[simp, grind =]
theorem shiftPoint_fst (c : ℝ) (p : ℝ × ℝ) : (shiftPoint c p).1 = p.1 + c := rfl

/-- Second coordinate of `shiftPoint c p` is `p.2 + c`. -/
@[simp, grind =]
theorem shiftPoint_snd (c : ℝ) (p : ℝ × ℝ) : (shiftPoint c p).2 = p.2 + c := rfl

/-- Shifting a planar point by `0` is the identity. -/
@[simp, grind =]
theorem shiftPoint_zero (p : ℝ × ℝ) : shiftPoint 0 p = p := by
  ext <;> simp

/-- Composition of two diagonal-parallel point shifts `shiftPoint c₂ ∘ shiftPoint c₁` equals
`shiftPoint (c₁ + c₂)`. -/
@[simp, grind =]
theorem shiftPoint_add (c₁ c₂ : ℝ) (p : ℝ × ℝ) :
    shiftPoint c₂ (shiftPoint c₁ p) = shiftPoint (c₁ + c₂) p := by
  ext <;> dsimp [shiftPoint] <;> ring

/-- Diagonal-parallel point shift `shiftPoint c` is injective for every $c \in \mathbb{R}$. -/
theorem shiftPoint_injective (c : ℝ) : Function.Injective (shiftPoint c) := fun _ _ h ↦ by
  rcases Prod.mk.inj h with ⟨h1, h2⟩
  exact Prod.ext (by linarith) (by linarith)

/-- Diagonal-parallel point shifts preserve `planarL1Dist`. -/
@[simp, grind =]
theorem planarL1Dist_shiftPoint (c : ℝ) (p q : ℝ × ℝ) :
    planarL1Dist (shiftPoint c p) (shiftPoint c q) = planarL1Dist p q := by
  rw [planarL1Dist_def, planarL1Dist_def, shiftPoint_fst, shiftPoint_snd, shiftPoint_fst,
    shiftPoint_snd]
  congr 1 <;> congr 1 <;> ring

/-- Diagonal-parallel point shifts preserve `planarDiagL1Dist`. -/
@[simp, grind =]
theorem planarDiagL1Dist_shiftPoint (c : ℝ) (p : ℝ × ℝ) :
    planarDiagL1Dist (shiftPoint c p) = planarDiagL1Dist p := by
  rw [planarDiagL1Dist_def, planarDiagL1Dist_def, shiftPoint_fst, shiftPoint_snd]
  congr 1; ring

/-- Diagonal-parallel point shifts preserve `persistenceLifespan`. -/
@[grind =]
theorem persistenceLifespan_shiftPoint (c : ℝ) (p : ℝ × ℝ) :
    persistenceLifespan (shiftPoint c p) = persistenceLifespan p := by
  rw [persistenceLifespan_apply, persistenceLifespan_apply, shiftPoint_fst, shiftPoint_snd]
  ring

/-- Diagonal-parallel point shifts preserve `planarBottleneckDist`. -/
@[simp, grind =]
theorem planarBottleneckDist_shiftPoint {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (c : ℝ) (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    planarBottleneckDist (shiftPoint c ∘ D₁) (shiftPoint c ∘ D₂) =
      planarBottleneckDist D₁ D₂ := by
  have hle : ∀ (r : ℝ) (A : ι₁ → ℝ × ℝ) (B : ι₂ → ℝ × ℝ),
      planarBottleneckDist (shiftPoint r ∘ A) (shiftPoint r ∘ B) ≤ planarBottleneckDist A B := by
    intro r A B
    obtain ⟨m, hm⟩ := exists_pequiv_planarMatchingCost_eq A B
    rw [← hm]
    refine (planarBottleneckDist_le_planarMatchingCost _ _ m).trans ?_
    refine planarMatchingCost_le_of_bounds (planarMatchingCost_nonneg A B m)
      (fun i j hij ↦ ?_) (fun i hi ↦ ?_) (fun j hj ↦ ?_)
    · simpa using (planarMatchingLeftCost_of_eq_some A B m hij).symm ▸
        planarMatchingLeftCost_le_planarMatchingCost A B m i
    · simpa using (planarMatchingLeftCost_of_eq_none A B m hi).symm ▸
        planarMatchingLeftCost_le_planarMatchingCost A B m i
    · simpa using (planarMatchingRightCost_of_symm_eq_none A B m hj).symm ▸
        planarMatchingRightCost_le_planarMatchingCost A B m j
  refine le_antisymm (hle c D₁ D₂) ?_
  have h1 : shiftPoint (-c) ∘ (shiftPoint c ∘ D₁) = D₁ := funext fun x ↦ by simp [Function.comp]
  have h2 : shiftPoint (-c) ∘ (shiftPoint c ∘ D₂) = D₂ := funext fun x ↦ by simp [Function.comp]
  simpa [h1, h2] using hle (-c) (shiftPoint c ∘ D₁) (shiftPoint c ∘ D₂)

private theorem offDiagMultiset_comp_shiftPoint {ι : Type*} [Fintype ι]
    (c : ℝ) (D : ι → ℝ × ℝ) :
    AlgebraicTopology.offDiagMultiset (shiftPoint c ∘ D) =
      (AlgebraicTopology.offDiagMultiset D).map (shiftPoint c) := by
  classical
  rw [AlgebraicTopology.offDiagMultiset_def, AlgebraicTopology.offDiagMultiset_def,
    ← Multiset.map_map, Multiset.filter_map]
  congr 1
  refine Multiset.filter_congr fun p _ ↦ ?_
  dsimp only [Function.comp_apply, shiftPoint_fst, shiftPoint_snd]
  exact ⟨fun h heq ↦ h (by rw [heq]), fun h heq ↦ h (by linarith)⟩

private theorem exists_ofFamily_eq (X : PlanarDiagramSpace) :
    ∃ (n : ℕ) (D : Fin n → ℝ × ℝ), X = ofFamily D := by
  induction X using Quotient.ind with | _ R =>
  refine ⟨R.1, R.2, ?_⟩
  rw [ofFamily_def]
  exact Quotient.sound
    ((planarBottleneckDist_comp_equiv_right R.2 R.2 (Fintype.equivFin (Fin R.1)).symm).trans
      (planarBottleneckDist_self R.2))

/-- Diagonal-parallel translation $\mathrm{shift}_c : \mathcal{D}_1 \to \mathcal{D}_1$ sending
$[D]$ to $[\mathrm{shiftPoint}_c \circ D]$. -/
noncomputable def shift (c : ℝ) : PlanarDiagramSpace → PlanarDiagramSpace :=
  Quotient.lift (fun R : RawPlanarDiagram ↦ ofFamily (shiftPoint c ∘ R.2)) fun R₁ R₂ h ↦ by
    rw [ofFamily_eq_ofFamily_iff, planarBottleneckDist_shiftPoint]
    exact h

/-- Definitional expansion of `shift c` as the quotient lift of `shiftPoint c ∘ ·`. -/
theorem shift_def (c : ℝ) (X : PlanarDiagramSpace) :
    shift c X =
      Quotient.lift (fun R : RawPlanarDiagram ↦ ofFamily (shiftPoint c ∘ R.2))
        (fun R₁ R₂ h ↦ (ofFamily_eq_ofFamily_iff _ _).mpr
          ((planarBottleneckDist_shiftPoint c R₁.2 R₂.2).trans h)) X := rfl

/-- Shifting a family-represented diagram `ofFamily D` by `c` yields
`ofFamily (shiftPoint c ∘ D)`. -/
@[simp, grind =]
theorem shift_ofFamily {ι : Type*} [Fintype ι] (c : ℝ) (D : ι → ℝ × ℝ) :
    shift c (ofFamily D) = ofFamily (shiftPoint c ∘ D) := by
  change ofFamily (shiftPoint c ∘ (D ∘ (Fintype.equivFin ι).symm)) = ofFamily (shiftPoint c ∘ D)
  exact ofFamily_comp_equiv (shiftPoint c ∘ D) (Fintype.equivFin ι).symm

/-- The off-diagonal multiset of `shift c X` is obtained by mapping `shiftPoint c` over
`offDiagMultiset X`. -/
@[simp, grind =]
theorem offDiagMultiset_shift (c : ℝ) (X : PlanarDiagramSpace) :
    offDiagMultiset (shift c X) = (offDiagMultiset X).map (shiftPoint c) := by
  obtain ⟨_, D, rfl⟩ := exists_ofFamily_eq X
  rw [shift_ofFamily, offDiagMultiset_ofFamily, offDiagMultiset_ofFamily,
    offDiagMultiset_comp_shiftPoint]

/-- Shifting a persistence diagram by `0` is the identity on `PlanarDiagramSpace`. -/
@[simp, grind =]
theorem shift_zero (X : PlanarDiagramSpace) : shift 0 X = X := by
  apply offDiagMultiset_injective
  rw [offDiagMultiset_shift]
  have hid : shiftPoint 0 = id := funext shiftPoint_zero
  rw [hid, Multiset.map_id]

/-- Additive splitting law `shift (c₁ + c₂) X = shift c₂ (shift c₁ X)` on
`PlanarDiagramSpace`. -/
@[grind =]
theorem shift_add (c₁ c₂ : ℝ) (X : PlanarDiagramSpace) :
    shift (c₁ + c₂) X = shift c₂ (shift c₁ X) := by
  apply offDiagMultiset_injective
  rw [offDiagMultiset_shift, offDiagMultiset_shift, offDiagMultiset_shift, Multiset.map_map]
  congr 1; funext p; exact (shiftPoint_add c₁ c₂ p).symm

/-- Composition of two diagonal-parallel diagram shifts `shift c₂ (shift c₁ X)` collapses to
`shift (c₁ + c₂) X`. -/
@[simp, grind =]
theorem shift_shift (c₁ c₂ : ℝ) (X : PlanarDiagramSpace) :
    shift c₂ (shift c₁ X) = shift (c₁ + c₂) X :=
  (shift_add c₁ c₂ X).symm

/-- Shifting `empty` by any real number `c` yields `empty`. -/
@[simp, grind =]
theorem shift_empty (c : ℝ) : shift c empty = empty := by
  apply offDiagMultiset_injective
  rw [offDiagMultiset_shift, offDiagMultiset_empty, Multiset.map_zero]

/-- Diagonal-parallel shifts preserve bottleneck distance on `PlanarDiagramSpace`. -/
@[simp, grind =]
theorem dist_shift (c : ℝ) (X₁ X₂ : PlanarDiagramSpace) :
    dist (shift c X₁) (shift c X₂) = dist X₁ X₂ := by
  obtain ⟨_, D₁, rfl⟩ := exists_ofFamily_eq X₁
  obtain ⟨_, D₂, rfl⟩ := exists_ofFamily_eq X₂
  rw [shift_ofFamily, shift_ofFamily, dist_ofFamily, dist_ofFamily,
    planarBottleneckDist_shiftPoint]

/-- Every diagonal-parallel shift `shift c` is a global isometry on `PlanarDiagramSpace`. -/
theorem isometry_shift (c : ℝ) : Isometry (shift c) :=
  Isometry.of_dist_eq (dist_shift c)

private theorem offDiagMultiset_sumElim {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    AlgebraicTopology.offDiagMultiset (Sum.elim D₁ D₂) =
      AlgebraicTopology.offDiagMultiset D₁ + AlgebraicTopology.offDiagMultiset D₂ := by
  classical
  ext q
  rw [Multiset.count_add, AlgebraicTopology.offDiagMultiset_def,
    AlgebraicTopology.offDiagMultiset_def, AlgebraicTopology.offDiagMultiset_def,
    Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
  by_cases hq : q.1 ≠ q.2
  · rw [ite_eq_left hq, ite_eq_left hq, ite_eq_left hq,
      Multiset.count_map, Multiset.count_map, Multiset.count_map]
    change ((Finset.univ : Finset (ι₁ ⊕ ι₂)).filter fun x ↦ q = Sum.elim D₁ D₂ x).card =
      ((Finset.univ : Finset ι₁).filter fun i ↦ q = D₁ i).card +
      ((Finset.univ : Finset ι₂).filter fun j ↦ q = D₂ j).card
    have heq : ((Finset.univ : Finset (ι₁ ⊕ ι₂)).filter fun x ↦ q = Sum.elim D₁ D₂ x) =
        (((Finset.univ : Finset ι₁).filter fun i ↦ q = D₁ i).map Function.Embedding.inl) ∪
        (((Finset.univ : Finset ι₂).filter fun j ↦ q = D₂ j).map Function.Embedding.inr) := by
      ext (_ | _) <;> simp
    have hdisj : Disjoint
        (((Finset.univ : Finset ι₁).filter fun i ↦ q = D₁ i).map Function.Embedding.inl)
        (((Finset.univ : Finset ι₂).filter fun j ↦ q = D₂ j).map Function.Embedding.inr) := by
      rw [Finset.disjoint_left]; rintro _ h1 h2
      rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨_, _, ⟨⟩⟩
    rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  · simp [hq]

/-- Multiset disjoint union $X_1 \sqcup X_2$ of two persistence diagrams in
`PlanarDiagramSpace`. -/
noncomputable def union : PlanarDiagramSpace → PlanarDiagramSpace → PlanarDiagramSpace :=
  Quotient.lift₂ (fun R₁ R₂ : RawPlanarDiagram ↦ ofFamily (Sum.elim R₁.2 R₂.2))
    fun R₁ R₂ S₁ S₂ h₁ h₂ ↦ by
      rw [ofFamily_eq_ofFamily_iff, planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq,
        offDiagMultiset_sumElim, offDiagMultiset_sumElim,
        (planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq R₁.2 S₁.2).mp h₁,
        (planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq R₂.2 S₂.2).mp h₂]

/-- Definitional expansion of `union` as the binary quotient lift of `Sum.elim`. -/
theorem union_def (X₁ X₂ : PlanarDiagramSpace) :
    union X₁ X₂ =
      Quotient.lift₂ (fun R₁ R₂ : RawPlanarDiagram ↦ ofFamily (Sum.elim R₁.2 R₂.2))
        (fun R₁ R₂ S₁ S₂ h₁ h₂ ↦ by
          rw [ofFamily_eq_ofFamily_iff, planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq,
            offDiagMultiset_sumElim, offDiagMultiset_sumElim,
            (planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq R₁.2 S₁.2).mp h₁,
            (planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq R₂.2 S₂.2).mp h₂]) X₁ X₂ := rfl

/-- Disjoint union of two family-represented diagrams is represented by `Sum.elim`. -/
@[simp, grind =]
theorem union_ofFamily {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    union (ofFamily D₁) (ofFamily D₂) = ofFamily (Sum.elim D₁ D₂) := by
  change ofFamily (Sum.elim (D₁ ∘ (Fintype.equivFin ι₁).symm)
    (D₂ ∘ (Fintype.equivFin ι₂).symm)) = ofFamily (Sum.elim D₁ D₂)
  rw [ofFamily_eq_ofFamily_iff, planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq,
    offDiagMultiset_sumElim, offDiagMultiset_sumElim,
    ← offDiagMultiset_ofFamily, ← offDiagMultiset_ofFamily,
    ← offDiagMultiset_ofFamily, ← offDiagMultiset_ofFamily,
    ofFamily_comp_equiv, ofFamily_comp_equiv]

/-- The off-diagonal multiset of `union X₁ X₂` is the multiset sum
`offDiagMultiset X₁ + offDiagMultiset X₂`. -/
@[simp, grind =]
theorem offDiagMultiset_union (X₁ X₂ : PlanarDiagramSpace) :
    offDiagMultiset (union X₁ X₂) = offDiagMultiset X₁ + offDiagMultiset X₂ := by
  obtain ⟨_, D₁, rfl⟩ := exists_ofFamily_eq X₁
  obtain ⟨_, D₂, rfl⟩ := exists_ofFamily_eq X₂
  rw [union_ofFamily, offDiagMultiset_ofFamily, offDiagMultiset_ofFamily,
    offDiagMultiset_ofFamily, offDiagMultiset_sumElim]

/-- Commutativity of multiset disjoint union on `PlanarDiagramSpace`. -/
theorem union_comm (X₁ X₂ : PlanarDiagramSpace) : union X₁ X₂ = union X₂ X₁ := by
  apply offDiagMultiset_injective
  rw [offDiagMultiset_union, offDiagMultiset_union, add_comm]

/-- Associativity of multiset disjoint union on `PlanarDiagramSpace`. -/
theorem union_assoc (X₁ X₂ X₃ : PlanarDiagramSpace) :
    union (union X₁ X₂) X₃ = union X₁ (union X₂ X₃) := by
  apply offDiagMultiset_injective
  rw [offDiagMultiset_union, offDiagMultiset_union, offDiagMultiset_union, offDiagMultiset_union,
    add_assoc]

/-- `empty` is a left identity for `union` on `PlanarDiagramSpace`. -/
@[simp, grind =]
theorem empty_union (X : PlanarDiagramSpace) : union empty X = X := by
  apply offDiagMultiset_injective
  rw [offDiagMultiset_union, offDiagMultiset_empty, zero_add]

/-- `empty` is a right identity for `union` on `PlanarDiagramSpace`. -/
@[simp, grind =]
theorem union_empty (X : PlanarDiagramSpace) : union X empty = X := by
  rw [union_comm, empty_union]

/-- Diagonal-parallel diagram shifts distribute over `union`. -/
@[simp, grind =]
theorem shift_union (c : ℝ) (X₁ X₂ : PlanarDiagramSpace) :
    shift c (union X₁ X₂) = union (shift c X₁) (shift c X₂) := by
  apply offDiagMultiset_injective
  rw [offDiagMultiset_shift, offDiagMultiset_union, Multiset.map_add,
    offDiagMultiset_union, offDiagMultiset_shift, offDiagMultiset_shift]

/-- Disjoint-union bottleneck subadditivity on `PlanarDiagramSpace`:
$\mathrm{dist}(X_1 \sqcup Y_1, X_2 \sqcup Y_2) \le
\max(\mathrm{dist}(X_1, X_2), \mathrm{dist}(Y_1, Y_2))$. -/
theorem dist_union_le_max (X₁ Y₁ X₂ Y₂ : PlanarDiagramSpace) :
    dist (union X₁ Y₁) (union X₂ Y₂) ≤ max (dist X₁ X₂) (dist Y₁ Y₂) := by
  obtain ⟨_, D₁, rfl⟩ := exists_ofFamily_eq X₁
  obtain ⟨_, E₁, rfl⟩ := exists_ofFamily_eq Y₁
  obtain ⟨_, D₂, rfl⟩ := exists_ofFamily_eq X₂
  obtain ⟨_, E₂, rfl⟩ := exists_ofFamily_eq Y₂
  rw [union_ofFamily, union_ofFamily, dist_ofFamily, dist_ofFamily, dist_ofFamily]
  exact planarBottleneckDist_sumElim_le_max D₁ E₁ D₂ E₂

/-- $y$-axis lifespan projection $\Pi_{\mathrm{life}} : \mathcal{D}_1 \to \mathcal{D}_1$ sending
each off-diagonal point $(b, d)$ to $(0, d - b)$ (`yAxisPoint (p.2 - p.1)`). -/
noncomputable def lifespanProjection : PlanarDiagramSpace → PlanarDiagramSpace :=
  Quotient.lift
    (fun R : RawPlanarDiagram ↦ ofFamily (fun i ↦ yAxisPoint ((R.2 i).2 - (R.2 i).1)))
    fun R₁ R₂ h ↦ by
      rw [ofFamily_eq_ofFamily_iff]
      exact le_antisymm
        ((planarBottleneckDist_persistenceLifespan_le R₁.2 R₂.2).trans_eq h)
        (planarBottleneckDist_nonneg _ _)

/-- Definitional expansion of `lifespanProjection` as the quotient lift sending each point
`(b, d)` to `yAxisPoint (d - b)`. -/
theorem lifespanProjection_def (X : PlanarDiagramSpace) :
    lifespanProjection X =
      Quotient.lift
        (fun R : RawPlanarDiagram ↦ ofFamily (fun i ↦ yAxisPoint ((R.2 i).2 - (R.2 i).1)))
        (fun R₁ R₂ h ↦ (ofFamily_eq_ofFamily_iff _ _).mpr (le_antisymm
          ((planarBottleneckDist_persistenceLifespan_le R₁.2 R₂.2).trans_eq h)
          (planarBottleneckDist_nonneg _ _))) X := rfl

/-- `lifespanProjection` on `ofFamily D` maps each point `D i` to
`yAxisPoint ((D i).2 - (D i).1)`. -/
@[simp, grind =]
theorem lifespanProjection_ofFamily {ι : Type*} [Fintype ι] (D : ι → ℝ × ℝ) :
    lifespanProjection (ofFamily D) = ofFamily (fun i ↦ yAxisPoint ((D i).2 - (D i).1)) := by
  change ofFamily ((fun p : ℝ × ℝ ↦ yAxisPoint (p.2 - p.1)) ∘ (D ∘ (Fintype.equivFin ι).symm)) =
    ofFamily ((fun p : ℝ × ℝ ↦ yAxisPoint (p.2 - p.1)) ∘ D)
  exact ofFamily_comp_equiv ((fun p : ℝ × ℝ ↦ yAxisPoint (p.2 - p.1)) ∘ D)
    (Fintype.equivFin ι).symm

/-- `PlanarDiagramSpace.lifespanProjection` contracts bottleneck distance:
$\mathrm{dist}(\Pi_{\mathrm{life}}(X_1), \Pi_{\mathrm{life}}(X_2)) \le \mathrm{dist}(X_1, X_2)$. -/
theorem dist_lifespanProjection_le (X₁ X₂ : PlanarDiagramSpace) :
    dist (lifespanProjection X₁) (lifespanProjection X₂) ≤ dist X₁ X₂ := by
  obtain ⟨_, D₁, rfl⟩ := exists_ofFamily_eq X₁
  obtain ⟨_, D₂, rfl⟩ := exists_ofFamily_eq X₂
  rw [lifespanProjection_ofFamily, lifespanProjection_ofFamily, dist_ofFamily, dist_ofFamily]
  exact planarBottleneckDist_persistenceLifespan_le D₁ D₂

/-- `PlanarDiagramSpace.lifespanProjection` is $1$-Lipschitz on `PlanarDiagramSpace`. -/
theorem lipschitzWith_one_lifespanProjection : LipschitzWith 1 lifespanProjection :=
  LipschitzWith.of_dist_le_mul fun X₁ X₂ ↦ by simpa using dist_lifespanProjection_le X₁ X₂

/-- `lifespanProjection` is invariant under diagonal-parallel diagram shifts `shift c`. -/
@[simp, grind =]
theorem lifespanProjection_shift (c : ℝ) (X : PlanarDiagramSpace) :
    lifespanProjection (shift c X) = lifespanProjection X := by
  obtain ⟨_, D, rfl⟩ := exists_ofFamily_eq X
  rw [shift_ofFamily, lifespanProjection_ofFamily, lifespanProjection_ofFamily]
  congr 1; funext i
  dsimp only [Function.comp_apply, shiftPoint_fst, shiftPoint_snd]
  congr 1; ring

/-- `lifespanProjection` fixes `empty`. -/
@[simp, grind =]
theorem lifespanProjection_empty : lifespanProjection empty = empty := by
  rw [empty_def, lifespanProjection_ofFamily]
  exact ofFamily_of_isEmpty _

/-- `lifespanProjection` distributes over `union`. -/
@[simp, grind =]
theorem lifespanProjection_union (X₁ X₂ : PlanarDiagramSpace) :
    lifespanProjection (union X₁ X₂) = union (lifespanProjection X₁) (lifespanProjection X₂) := by
  obtain ⟨_, D₁, rfl⟩ := exists_ofFamily_eq X₁
  obtain ⟨_, D₂, rfl⟩ := exists_ofFamily_eq X₂
  rw [union_ofFamily, lifespanProjection_ofFamily, lifespanProjection_ofFamily,
    lifespanProjection_ofFamily, union_ofFamily]
  congr 1; funext x; cases x <;> rfl

/-- Non-vacuity witness on `PlanarDiagramSpace` exhibiting a non-empty shifted diagram whose
lifespan projection recovers the unshifted $y$-axis point. -/
theorem exists_planarDiagramSpace_shift_ne_empty_and_lifespanProjection :
    ∃ X : PlanarDiagramSpace, X ≠ empty ∧ shift 2 X ≠ X ∧
      lifespanProjection (shift 2 X) = ofFamily (fun _ : Fin 1 ↦ yAxisPoint 1) := by
  let X : PlanarDiagramSpace := ofFamily (fun _ : Fin 1 ↦ yAxisPoint 1)
  refine ⟨X, ?_, ?_, ?_⟩
  · intro h
    have hcnt := congrArg (Multiset.count (0, 1) ∘ offDiagMultiset) h
    dsimp only [Function.comp_apply, X] at hcnt
    rw [offDiagMultiset_empty, Multiset.count_zero, offDiagMultiset_ofFamily,
      AlgebraicTopology.offDiagMultiset_def, Multiset.count_filter,
      ite_eq_left (by norm_num : (0 : ℝ) ≠ 1)] at hcnt
    simp [yAxisPoint_def] at hcnt
  · intro h
    have hcnt := congrArg (Multiset.count (2, 3) ∘ offDiagMultiset) h
    dsimp only [Function.comp_apply, X] at hcnt
    rw [offDiagMultiset_shift, offDiagMultiset_ofFamily,
      AlgebraicTopology.offDiagMultiset_def] at hcnt
    simp [yAxisPoint_def, shiftPoint_def] at hcnt
    norm_num at hcnt
  · dsimp only [X]
    rw [lifespanProjection_shift, lifespanProjection_ofFamily]
    congr 1; funext _; simp

end PlanarDiagramSpace

end AlgebraicTopology
