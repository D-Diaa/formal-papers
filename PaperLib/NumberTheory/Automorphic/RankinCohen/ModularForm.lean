module

public import PaperLib.NumberTheory.Automorphic.RankinCohen.Bracket

/-!
# Bundled Modular and Cusp Forms for Rankin–Cohen Brackets

Using the cusp-decay estimates for iterated normalized derivatives and Cohen's slash equivariance
theorem from `PaperLib.NumberTheory.Automorphic.RankinCohen.Bracket`, this module establishes
cusp boundedness (`isBoundedAtImInfty_rankinCohenBracket`) and automatic cusp vanishing at every
positive order $n \ge 1$ (`isZeroAtImInfty_rankinCohenBracket`) for Rankin–Cohen brackets. It
bundles the brackets as modular forms (`rankinCohen`), cusp forms (`rankinCohenCusp`,
`rankinCohenZeroCuspLeft`, `rankinCohenZeroCuspRight`), and $\mathbb{C}$-bilinear maps for
arbitrary determinant-$1$ subgroups $\Gamma \le \mathrm{GL}_2(\mathbb{R})$, proves the level-one
cusp-form discriminant identity `rankinCohenCusp_E₄_E₆` and its non-vanishing, and exhibits
concrete non-vacuity and non-tautology witnesses (`exists_rankinCohenBracket_ne_zero`,
`exists_rankinCohenBracket_eq_zero`). All results are proved unconditionally under standard Lean
axioms.

## Main definitions

- `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohen`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenBilin`: bundled modular-form lift and
  $\mathbb{C}$-bilinear bracket on $M_{k_1}(\Gamma) \times M_{k_2}(\Gamma)$.
- `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenCusp`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenCuspBilin`: bundled cusp-form lift
  and $\mathbb{C}$-bilinear bracket for $n \ge 1$.
- `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenZeroCuspLeft`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenZeroCuspRight`: cusp-form lifts at
  $n = 0$ when one factor is cuspidal.

## Main results

- `PaperLib.NumberTheory.Automorphic.RankinCohen.isBoundedAtImInfty_rankinCohenBracket`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.isZeroAtImInfty_rankinCohenBracket`: cusp
  boundedness for all $n \ge 0$ and cusp vanishing for $n \ge 1$.
- `PaperLib.NumberTheory.Automorphic.RankinCohen.coe_rankinCohen`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohen_apply`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenBilin_apply`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.coe_rankinCohenCusp`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenCusp_apply`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.coe_modularForm_rankinCohenCusp`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenCuspBilin_apply`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.coe_rankinCohenZeroCuspLeft`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.coe_rankinCohenZeroCuspRight`: coercion and
  evaluation lemmas for the bundled brackets.
- `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenCusp_E₄_E₆`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenCusp_E₄_E₆_ne_zero`: level-one
  cusp-form discriminant identity $[E_4, E_6]_1^{(4, 6)} = -3456\,\Delta$ and non-vanishing.
- `PaperLib.NumberTheory.Automorphic.RankinCohen.exists_rankinCohenBracket_ne_zero`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.exists_rankinCohenBracket_eq_zero`: concrete
  non-vacuity and non-tautology witnesses.

## References

- H. Cohen, *Sums involving the values at negative integers of L-functions of quadratic
  characters* (1975), Math. Ann. 217, 271–285, doi:10.1007/bf01436180.
- T. Miyake, *Modular Forms* (1989), Springer, doi:10.1007/3-540-29593-3,
  ISBN 978-3-662-22188-4.
- N. Koblitz, *Introduction to Elliptic Curves and Modular Forms* (1993), Springer,
  doi:10.1007/978-1-4612-0909-6, ISBN 978-1-4612-6942-7.
- D. Zagier, *Modular forms and differential operators* (1994), Proc. Indian Acad. Sci. Math. Sci.
  104, 57–75, doi:10.1007/bf02830874.
- F. Diamond, J. Shurman, *A First Course in Modular Forms* (2005), Springer,
  doi:10.1007/b138781, ISBN 978-0-387-23229-4.
- H. Cohen, F. Strömberg, *Modular Forms: A Classical Approach* (2017), AMS Graduate Studies in
  Mathematics 179, doi:10.1090/gsm/179, ISBN 978-1-4704-4081-7.

## Tags

modular form, cusp form, rankin-cohen bracket, bilinear operator, discriminant
-/

public noncomputable section

open UpperHalfPlane hiding I
open Real Complex Polynomial OnePoint Derivative ModularForm
open scoped Manifold MatrixGroups ModularForm Topology

namespace PaperLib.NumberTheory.Automorphic.RankinCohen

/-! ### 1. Cusp Growth, Modularity, and Automatic Cuspidality of Rankin–Cohen Brackets -/

/-- For holomorphic functions $F, G : \mathbb{H} \to \mathbb{C}$ bounded at $i\infty$, every
Rankin–Cohen bracket $[F, G]_n^{(k_1, k_2)}$ ($n \ge 0$) is bounded at $i\infty$. -/
theorem isBoundedAtImInfty_rankinCohenBracket {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G)
    (hbF : IsBoundedAtImInfty F) (hbG : IsBoundedAtImInfty G) (k₁ k₂ : ℤ) (n : ℕ) :
    IsBoundedAtImInfty (rankinCohenBracket k₁ k₂ n F G) := by
  rw [rankinCohenBracket_def]
  exact Finset.sum_induction _ IsBoundedAtImInfty (fun _ _ ha hb ↦ ha.add hb)
    zero_form_isBoundedAtImInfty fun r _ ↦
      ((isBoundedAtImInfty_iteratedNormalizedDeriv hF hbF r).mul
        (isBoundedAtImInfty_iteratedNormalizedDeriv hG hbG (n - r))).const_smul_left _

/-- For holomorphic functions $F, G : \mathbb{H} \to \mathbb{C}$ bounded at $i\infty$, every
positive-order Rankin–Cohen bracket $[F, G]_n^{(k_1, k_2)}$ ($n \ge 1$) vanishes at $i\infty$. -/
theorem isZeroAtImInfty_rankinCohenBracket {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G)
    (hbF : IsBoundedAtImInfty F) (hbG : IsBoundedAtImInfty G) (k₁ k₂ : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    IsZeroAtImInfty (rankinCohenBracket k₁ k₂ n F G) := by
  rw [rankinCohenBracket_def]
  refine Finset.sum_induction _ IsZeroAtImInfty (fun _ _ ha hb ↦ ha.add hb)
    (Filter.zero_zeroAtFilter _) fun r _ ↦ ?_
  by_cases hr0 : r = 0
  · subst hr0; simp only [Nat.sub_zero, iteratedNormalizedDeriv_zero]
    exact (hbF.mul_zeroAtFilter (isZeroAtImInfty_iteratedNormalizedDeriv hG hbG hn)).smul _
  · have hr1 := Nat.one_le_iff_ne_zero.mpr hr0
    exact ((isZeroAtImInfty_iteratedNormalizedDeriv hF hbF hr1).mul_boundedAtFilter
      (isBoundedAtImInfty_iteratedNormalizedDeriv hG hbG (n - r))).smul _

/-- Bundled $n$-th Rankin–Cohen modular form $[F, G]_n^{(k_1, k_2)} \in M_{k_1 + k_2 + 2n}(\Gamma)$
for any subgroup $\Gamma \le \mathrm{GL}_2(\mathbb{R})$ with `Γ.HasDetOne`. -/
@[expose]
def rankinCohen {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (k₁ k₂ : ℤ) (n : ℕ)
    (F : ModularForm Γ k₁) (G : ModularForm Γ k₂) : ModularForm Γ (k₁ + k₂ + 2 * n) where
  toFun := rankinCohenBracket k₁ k₂ n F G
  slash_action_eq' _ hγ :=
    rankinCohenBracket_slash_invariant F.holo' G.holo' k₁ k₂ n
      (fun γ hγ ↦ SlashInvariantForm.slash_action_eqn F γ hγ)
      (fun γ hγ ↦ SlashInvariantForm.slash_action_eqn G γ hγ) hγ
  holo' := rankinCohenBracket_mdifferentiable F.holo' G.holo' k₁ k₂ n
  bdd_at_cusps' {c} hc := by
    obtain ⟨g, hg⟩ := OnePoint.exists_mem_SL2 ℝ c
    have hF' : MDiff (F : ℍ → ℂ) := F.holo'
    have hG' : MDiff (G : ℍ → ℂ) := G.holo'
    have hdet : (Matrix.SpecialLinearGroup.mapGL ℝ g).val.det = 1 := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp
    rw [OnePoint.isBoundedAt_iff hg,
      ← rankinCohenBracket_slash_of_det_eq_one hF' hG' k₁ k₂ n hdet]
    exact isBoundedAtImInfty_rankinCohenBracket (hF'.slash k₁ _) (hG'.slash k₂ _)
      (F.bdd_at_cusps' hc _ hg) (G.bdd_at_cusps' hc _ hg) k₁ k₂ n

/-- Coercing `rankinCohen k₁ k₂ n F G` to `ℍ → ℂ` recovers `rankinCohenBracket k₁ k₂ n F G`. -/
@[simp, grind =]
theorem coe_rankinCohen {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (k₁ k₂ : ℤ) (n : ℕ)
    (F : ModularForm Γ k₁) (G : ModularForm Γ k₂) :
    ⇑(rankinCohen k₁ k₂ n F G) = rankinCohenBracket k₁ k₂ n F G := rfl

/-- Pointwise evaluation of `rankinCohen k₁ k₂ n F G` agrees with `rankinCohenBracket`. -/
@[grind =]
theorem rankinCohen_apply {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (k₁ k₂ : ℤ) (n : ℕ)
    (F : ModularForm Γ k₁) (G : ModularForm Γ k₂) (τ : ℍ) :
    rankinCohen k₁ k₂ n F G τ = rankinCohenBracket k₁ k₂ n F G τ := rfl

/-- The $n$-th Rankin–Cohen bracket bundled as a $\mathbb{C}$-bilinear map
$M_{k_1}(\Gamma) \toₗ[\mathbb{C}] M_{k_2}(\Gamma) \toₗ[\mathbb{C}] M_{k_1 + k_2 + 2n}(\Gamma)$. -/
@[expose]
def rankinCohenBilin (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne] (k₁ k₂ : ℤ) (n : ℕ) :
    ModularForm Γ k₁ →ₗ[ℂ] ModularForm Γ k₂ →ₗ[ℂ] ModularForm Γ (k₁ + k₂ + 2 * n) where
  toFun F :=
    { toFun := fun G ↦ rankinCohen k₁ k₂ n F G
      map_add' := fun G₁ G₂ ↦ ext fun τ ↦
        congrFun (rankinCohenBracket_add_right (G₁ := (G₁ : ℍ → ℂ)) (G₂ := (G₂ : ℍ → ℂ))
          F G₁.holo' G₂.holo' k₁ k₂ n) τ
      map_smul' := fun c G ↦ ext fun τ ↦
        congrFun (rankinCohenBracket_smul_right (G := (G : ℍ → ℂ)) c F G.holo' k₁ k₂ n) τ }
  map_add' F₁ F₂ := LinearMap.ext fun G ↦ ext fun τ ↦
    congrFun (rankinCohenBracket_add_left (F₁ := (F₁ : ℍ → ℂ)) (F₂ := (F₂ : ℍ → ℂ))
      F₁.holo' F₂.holo' G k₁ k₂ n) τ
  map_smul' c F := LinearMap.ext fun G ↦ ext fun τ ↦
    congrFun (rankinCohenBracket_smul_left (F := (F : ℍ → ℂ)) c F.holo' G k₁ k₂ n) τ

/-- Evaluation of the bilinear map `rankinCohenBilin Γ k₁ k₂ n` on modular forms `F` and `G`. -/
@[simp, grind =]
theorem rankinCohenBilin_apply {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (k₁ k₂ : ℤ) (n : ℕ)
    (F : ModularForm Γ k₁) (G : ModularForm Γ k₂) :
    rankinCohenBilin Γ k₁ k₂ n F G = rankinCohen k₁ k₂ n F G := rfl

/-- **Automatic cuspidality of positive-order Rankin–Cohen brackets**: for $n \ge 1$, the bracket
$[F, G]_n^{(k_1, k_2)}$ of any two modular forms $F \in M_{k_1}(\Gamma)$ and $G \in M_{k_2}(\Gamma)$
vanishes at every cusp of $\Gamma$ and therefore defines a cusp form in $S_{k_1 + k_2 + 2n}(\Gamma)$
without assuming that either $F$ or $G$ is a cusp form. -/
@[expose]
def rankinCohenCusp {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (k₁ k₂ : ℤ) (n : ℕ) (hn : 1 ≤ n)
    (F : ModularForm Γ k₁) (G : ModularForm Γ k₂) : CuspForm Γ (k₁ + k₂ + 2 * n) where
  toSlashInvariantForm := (rankinCohen k₁ k₂ n F G).toSlashInvariantForm
  holo' := (rankinCohen k₁ k₂ n F G).holo'
  zero_at_cusps' {c} hc := by
    obtain ⟨g, hg⟩ := OnePoint.exists_mem_SL2 ℝ c
    have hF' : MDiff (F : ℍ → ℂ) := F.holo'
    have hG' : MDiff (G : ℍ → ℂ) := G.holo'
    have hdet : (Matrix.SpecialLinearGroup.mapGL ℝ g).val.det = 1 := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp
    rw [OnePoint.isZeroAt_iff hg]
    change IsZeroAtImInfty (rankinCohenBracket k₁ k₂ n (F : ℍ → ℂ) (G : ℍ → ℂ)
      ∣[k₁ + k₂ + 2 * (n : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ g)
    rw [← rankinCohenBracket_slash_of_det_eq_one hF' hG' k₁ k₂ n hdet]
    exact isZeroAtImInfty_rankinCohenBracket (hF'.slash k₁ _) (hG'.slash k₂ _)
      (F.bdd_at_cusps' hc _ hg) (G.bdd_at_cusps' hc _ hg) k₁ k₂ hn

/-- Coercing `rankinCohenCusp k₁ k₂ n hn F G` to `ℍ → ℂ` recovers `rankinCohenBracket`. -/
@[simp, grind =]
theorem coe_rankinCohenCusp {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (k₁ k₂ : ℤ) (n : ℕ)
    (hn : 1 ≤ n) (F : ModularForm Γ k₁) (G : ModularForm Γ k₂) :
    ⇑(rankinCohenCusp k₁ k₂ n hn F G) = rankinCohenBracket k₁ k₂ n F G := rfl

/-- Pointwise evaluation of `rankinCohenCusp k₁ k₂ n hn F G` agrees with `rankinCohenBracket`. -/
@[grind =]
theorem rankinCohenCusp_apply {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (k₁ k₂ : ℤ) (n : ℕ)
    (hn : 1 ≤ n) (F : ModularForm Γ k₁) (G : ModularForm Γ k₂) (τ : ℍ) :
    rankinCohenCusp k₁ k₂ n hn F G τ = rankinCohenBracket k₁ k₂ n F G τ := rfl

/-- Coercing `rankinCohenCusp` to `ModularForm` recovers `rankinCohen`. -/
@[simp]
theorem coe_modularForm_rankinCohenCusp {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (k₁ k₂ : ℤ) (n : ℕ) (hn : 1 ≤ n) (F : ModularForm Γ k₁) (G : ModularForm Γ k₂) :
    (rankinCohenCusp k₁ k₂ n hn F G : ModularForm Γ (k₁ + k₂ + 2 * n)) =
      rankinCohen k₁ k₂ n F G := by ext τ; rfl

/-- For $n \ge 1$, the $n$-th Rankin–Cohen bracket bundled as a $\mathbb{C}$-bilinear map
$M_{k_1}(\Gamma) \toₗ[\mathbb{C}] M_{k_2}(\Gamma) \toₗ[\mathbb{C}] S_{k_1 + k_2 + 2n}(\Gamma)$. -/
@[expose]
def rankinCohenCuspBilin (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne]
    (k₁ k₂ : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    ModularForm Γ k₁ →ₗ[ℂ] ModularForm Γ k₂ →ₗ[ℂ] CuspForm Γ (k₁ + k₂ + 2 * n) where
  toFun F :=
    { toFun := fun G ↦ rankinCohenCusp k₁ k₂ n hn F G
      map_add' := fun G₁ G₂ ↦ CuspForm.ext fun τ ↦
        congrFun (rankinCohenBracket_add_right (G₁ := (G₁ : ℍ → ℂ)) (G₂ := (G₂ : ℍ → ℂ))
          F G₁.holo' G₂.holo' k₁ k₂ n) τ
      map_smul' := fun c G ↦ CuspForm.ext fun τ ↦
        congrFun (rankinCohenBracket_smul_right (G := (G : ℍ → ℂ)) c F G.holo' k₁ k₂ n) τ }
  map_add' F₁ F₂ := LinearMap.ext fun G ↦ CuspForm.ext fun τ ↦
    congrFun (rankinCohenBracket_add_left (F₁ := (F₁ : ℍ → ℂ)) (F₂ := (F₂ : ℍ → ℂ))
      F₁.holo' F₂.holo' G k₁ k₂ n) τ
  map_smul' c F := LinearMap.ext fun G ↦ CuspForm.ext fun τ ↦
    congrFun (rankinCohenBracket_smul_left (F := (F : ℍ → ℂ)) c F.holo' G k₁ k₂ n) τ

/-- Evaluation of the bilinear map `rankinCohenCuspBilin Γ k₁ k₂ n hn` on modular forms `F`, `G`. -/
@[simp, grind =]
theorem rankinCohenCuspBilin_apply {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (k₁ k₂ : ℤ) (n : ℕ) (hn : 1 ≤ n) (F : ModularForm Γ k₁) (G : ModularForm Γ k₂) :
    rankinCohenCuspBilin Γ k₁ k₂ n hn F G = rankinCohenCusp k₁ k₂ n hn F G := rfl

/-- At $n = 0$, the bracket $[F, G]_0^{(k_1, k_2)} = F \cdot G$ lifts to $S_{k_1 + k_2}(\Gamma)$
whenever the left factor $F$ is a cusp form. -/
@[expose]
def rankinCohenZeroCuspLeft {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {k₁ k₂ : ℤ}
    (F : CuspForm Γ k₁) (G : ModularForm Γ k₂) : CuspForm Γ (k₁ + k₂) :=
  (F.mulModularForm G).copy (rankinCohenBracket k₁ k₂ 0 F G) (rankinCohenBracket_zero k₁ k₂ F G)

/-- Coercing `rankinCohenZeroCuspLeft F G` to `ℍ → ℂ` recovers `rankinCohenBracket k₁ k₂ 0 F G`. -/
@[simp, grind =]
theorem coe_rankinCohenZeroCuspLeft {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {k₁ k₂ : ℤ}
    (F : CuspForm Γ k₁) (G : ModularForm Γ k₂) :
    ⇑(rankinCohenZeroCuspLeft F G) = rankinCohenBracket k₁ k₂ 0 F G := rfl

/-- At $n = 0$, the bracket $[F, G]_0^{(k_1, k_2)} = F \cdot G$ lifts to $S_{k_1 + k_2}(\Gamma)$
whenever the right factor $G$ is a cusp form. -/
@[expose]
def rankinCohenZeroCuspRight {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {k₁ k₂ : ℤ}
    (F : ModularForm Γ k₁) (G : CuspForm Γ k₂) : CuspForm Γ (k₁ + k₂) :=
  (CuspForm.mcast (add_comm k₂ k₁) (G.mulModularForm F)).copy (rankinCohenBracket k₁ k₂ 0 F G)
    (by rw [rankinCohenBracket_zero]; ext τ; exact mul_comm (F τ) (G τ))

/-- Coercing `rankinCohenZeroCuspRight F G` to `ℍ → ℂ` recovers `rankinCohenBracket k₁ k₂ 0 F G`. -/
@[simp, grind =]
theorem coe_rankinCohenZeroCuspRight {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {k₁ k₂ : ℤ}
    (F : ModularForm Γ k₁) (G : CuspForm Γ k₂) :
    ⇑(rankinCohenZeroCuspRight F G) = rankinCohenBracket k₁ k₂ 0 F G := rfl

/-! ### 2. Level-One Discriminant Identity and Concrete Non-Vacuity Witnesses -/

/-- Bundled level-one cusp-form identity
`rankinCohenCusp 4 6 1 (le_rfl : 1 ≤ 1) ModularForm.E₄ ModularForm.E₆ =
  (-3456 : ℂ) • CuspForm.discriminant`. -/
theorem rankinCohenCusp_E₄_E₆ :
    rankinCohenCusp 4 6 1 (le_rfl : 1 ≤ 1) ModularForm.E₄ ModularForm.E₆ =
      (-3456 : ℂ) • CuspForm.discriminant := by
  apply DFunLike.coe_injective
  rw [coe_rankinCohenCusp, rankinCohenBracket_E₄_E₆, FunLike.coe_smul, CuspForm.coe_discriminant]

/-- Non-vanishing of the bundled level-one cusp form
`rankinCohenCusp 4 6 1 (le_rfl : 1 ≤ 1) ModularForm.E₄ ModularForm.E₆ ≠ 0`. -/
theorem rankinCohenCusp_E₄_E₆_ne_zero :
    rankinCohenCusp 4 6 1 (le_rfl : 1 ≤ 1) ModularForm.E₄ ModularForm.E₆ ≠ 0 := by
  intro h0
  exact rankinCohenBracket_E₄_E₆_ne_zero (congrArg DFunLike.coe h0)

private lemma normalizedDerivOfComplex_cexp_two_pi_I :
    D (fun τ : ℍ ↦ Complex.exp (2 * Real.pi * Complex.I * τ)) =
      fun τ : ℍ ↦ Complex.exp (2 * Real.pi * Complex.I * τ) := by
  ext τ
  have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp ((2 * (π : ℂ) * I) * w))
      (Complex.exp ((2 * (π : ℂ) * I) * (τ : ℂ)) * (2 * (π : ℂ) * I)) ↑τ :=
    HasDerivAt.comp (h := fun w : ℂ ↦ (2 * (π : ℂ) * I) * w) (h₂ := Complex.exp) (τ : ℂ)
      (Complex.hasDerivAt_exp _)
      (by simpa using (hasDerivAt_id (τ : ℂ)).const_mul (2 * (π : ℂ) * I))
  have hev : ((fun z : ℍ ↦ Complex.exp (2 * (π : ℂ) * I * z)) ∘ ofComplex) =ᶠ[𝓝 ↑τ]
      fun w : ℂ ↦ Complex.exp ((2 * (π : ℂ) * I) * w) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    simp [ofComplex_apply_of_im_pos hw]
  simp only [normalizedDerivOfComplex, (hd.congr_of_eventuallyEq hev).deriv]
  have hpi : 2 * (π : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero]
  rw [mul_comm (Complex.exp _), inv_mul_cancel_left₀ hpi]

private lemma iteratedNormalizedDeriv_cexp_two_pi_I (r : ℕ) :
    iteratedNormalizedDeriv r (fun τ : ℍ ↦ Complex.exp (2 * Real.pi * Complex.I * τ)) =
      fun τ : ℍ ↦ Complex.exp (2 * Real.pi * Complex.I * τ) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [iteratedNormalizedDeriv_succ, ih, normalizedDerivOfComplex_cexp_two_pi_I]

private lemma mdifferentiable_cexp_two_pi_I :
    MDiff (fun τ : ℍ ↦ Complex.exp (2 * Real.pi * Complex.I * τ)) := by
  rw [mdifferentiable_iff]
  have hd : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.exp (2 * (π : ℂ) * I * w))
      {z : ℂ | 0 < z.im} :=
    (Complex.differentiable_exp.comp
      (differentiable_id.const_mul (2 * (π : ℂ) * I))).differentiableOn
  exact hd.congr fun w hw ↦ by simp [ofComplex_apply_of_im_pos hw]

/-- Non-vacuity witness: for every integer weight $k_1 \ge 1$, arbitrary $k_2 \in \mathbb{Z}$, and
order $n \in \mathbb{N}$, there exist holomorphic functions $F, G : \mathbb{H} \to \mathbb{C}$
($F = 1$ and $G(\tau) = e^{2\pi i \tau}$) whose $n$-th Rankin–Cohen bracket is nonzero. -/
theorem exists_rankinCohenBracket_ne_zero {k₁ : ℤ} (hk₁ : 1 ≤ k₁) (k₂ : ℤ) (n : ℕ) :
    ∃ F G : ℍ → ℂ, MDiff F ∧ MDiff G ∧ rankinCohenBracket k₁ k₂ n F G ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k₁ = (m : ℤ) + 1 := ⟨(k₁ - 1).toNat, by omega⟩
  refine ⟨fun _ ↦ 1, fun τ ↦ Complex.exp (2 * Real.pi * Complex.I * τ),
    mdifferentiable_const, mdifferentiable_cexp_two_pi_I, fun hzero ↦ ?_⟩
  have hval := congrFun hzero UpperHalfPlane.I
  rw [rankinCohenBracket_apply, Finset.sum_eq_single 0] at hval
  · simp only [pow_zero, one_mul, Nat.sub_zero, Ring.choose_zero_right, mul_one,
      iteratedNormalizedDeriv_zero, iteratedNormalizedDeriv_cexp_two_pi_I, Pi.zero_apply] at hval
    rw [Ring.choose_eq_smul, smul_eq_mul, descPochhammer_smeval_eq_ascPochhammer,
      ascPochhammer_smeval_eq_eval,
      show (((m : ℤ) + 1 : ℤ) : ℂ) + (n : ℂ) - 1 - (n : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by
        push_cast; ring,
      ← ascPochhammer_eval_cast ℂ n (m + 1)] at hval
    have hpoch_pos : 0 < (ascPochhammer ℕ n).eval (m + 1) :=
      ascPochhammer_pos n (m + 1) (Nat.succ_pos m)
    exact mul_ne_zero
      (mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero))
        (Nat.cast_ne_zero.mpr hpoch_pos.ne'))
      (Complex.exp_ne_zero _) hval
  · intro r _ hr0
    simp [iteratedNormalizedDeriv_const (1 : ℂ) (Nat.one_le_iff_ne_zero.mpr hr0)]
  · simp

/-- Non-tautology witness: there exists a nonconstant holomorphic $F : \mathbb{H} \to \mathbb{C}$
($D F \ne 0$) whose odd self-bracket $[F, F]_{2m + 1}^{(k, k)}$ vanishes identically. -/
theorem exists_rankinCohenBracket_eq_zero (k : ℤ) (m : ℕ) :
    ∃ F : ℍ → ℂ, MDiff F ∧ D F ≠ 0 ∧ rankinCohenBracket k k (2 * m + 1) F F = 0 := by
  refine ⟨fun τ ↦ Complex.exp (2 * Real.pi * Complex.I * τ),
    mdifferentiable_cexp_two_pi_I, ?_, rankinCohenBracket_self_odd k m _⟩
  rw [normalizedDerivOfComplex_cexp_two_pi_I]
  exact fun h0 ↦ Complex.exp_ne_zero _ (congrFun h0 UpperHalfPlane.I)

end PaperLib.NumberTheory.Automorphic.RankinCohen

end
