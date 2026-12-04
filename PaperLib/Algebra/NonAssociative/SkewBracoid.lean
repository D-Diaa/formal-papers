module

public import PaperLib.Algebra.SkewBrace.Subbrace
public import PaperLib.Algebra.YangBaxter.SkewBrace

/-!
# Skew Bracoids, Strong Left Ideal Quotients, and Yang--Baxter Solutions

This module formalizes **skew bracoids** (Martin-Lyons--Truman) and the construction of right
non-degenerate set-theoretic solutions of the Yang--Baxter equation from skew bracoids containing
a skew brace (Colazzo--Koch--Martin-Lyons--Truman):

- A **skew bracoid** (`PaperLib.SkewBracoid G N`) consists of a multiplicative group $(G, \cdot)$,
  an additive group $(N, +)$, and a transitive left action $\odot : G \to N \to N$ satisfying the
  **bracoid relation**
  $$g \odot (\eta + \mu) = (g \odot \eta) - (g \odot 0) + (g \odot \mu)$$
  for all $g \in G$ and $\eta, \mu \in N$.
- Associated to any skew bracoid is the **gamma-function** $\gamma : G \to \mathrm{Aut}(N, +)$
  given by $\gamma(g)(\eta) = -(g \odot 0) + (g \odot \eta)$, which is a group homomorphism.
- A skew bracoid is **reduced** (`PaperLib.SkewBracoid.IsReduced`) if the action $\odot$ is
  faithful, i.e.,
  $\mathrm{ker}(\odot) = \{g \in G \mid \forall \eta \in N,\, g \odot \eta = \eta\} = \{1\}$.
- **Martin-Lyons--Truman quotient bracoid (`PaperLib.SkewBracoid.StrongLeftIdealQuotient`)**: given
  a skew left brace $B$ and a strong left ideal $S \le B$, the quotient additive group $B / S_+$
  carries a canonical skew bracoid action of $(B, \cdot)$ via $b \odot (c + S) = (b \cdot c) + S$.
  Moreover, $S$ is a two-sided ideal of $B$ if and only if $S$ acts trivially on $B / S_+$, in
  which case the action kernel equals `S.toSubgroup`.
- **Colazzo--Koch--Martin-Lyons--Truman brace containment (`PaperLib.SkewBracoid.ContainsBrace`)**:
  a skew bracoid $(G, N)$ **contains a skew brace** if there is a subgroup $K \le G$ whose
  restricted action on $N$ is transitive and regular (i.e., $k \mapsto k \odot 0$ is a bijection
  $K \xrightarrow{\sim} N$). Writing $\iota : N \xrightarrow{\sim} K \subseteq G$ for the
  inverse of $k \mapsto k \odot 0$, the map $R(x, y) = (\lambda_x(y), \rho_y(x))$ with
  $$\lambda_x(y) = \iota(\gamma_x(y \odot 0)) = \iota(-(x \odot 0) + (x \odot (y \odot 0))), \quad
    \rho_y(x) = (\lambda_x(y))^{-1} \cdot x \cdot y$$
  is a **right non-degenerate** set-theoretic solution of the Yang--Baxter equation on $G$.

## Main declarations

- `PaperLib.YangBaxter.IsLeftNondegenerateYBESolution`,
  `PaperLib.YangBaxter.IsRightNondegenerateYBESolution`,
  `PaperLib.YangBaxter.isNondegenerateYBESolution_iff_left_and_right`:
  one-sided non-degeneracy predicates.
- `PaperLib.SkewBracoid`, `PaperLib.SkewBracoid.gammaFun`, `PaperLib.SkewBracoid.gammaAddAut`,
  `PaperLib.SkewBracoid.gamma`, `PaperLib.SkewBracoid.IsReduced`,
  `PaperLib.SkewBracoid.actionKer`, `PaperLib.SkewBracoid.ofSkewLeftBrace`,
  `PaperLib.SkewBracoid.transportAddEquiv`: skew bracoid typeclass, $\gamma$-action, reducedness,
  transport across additive group isomorphisms, and embedding of skew left braces.
- `PaperLib.SkewBracoid.StrongLeftIdealQuotient`,
  `PaperLib.SkewBracoid.StrongLeftIdealQuotient.instSkewBracoid`,
  `PaperLib.SkewBracoid.StrongLeftIdealQuotient.actionKer_eq_toSubgroup_of_isIdeal`,
  `PaperLib.SkewBracoid.StrongLeftIdealQuotient.isIdeal_iff_toSubgroup_le_actionKer`:
  Martin-Lyons--Truman quotient construction from strong left ideals.
- `PaperLib.SkewBracoid.ContainsBrace`, `PaperLib.SkewBracoid.ContainsBrace.sectionFun`,
  `PaperLib.SkewBracoid.ContainsBrace.lambdaFun`, `PaperLib.SkewBracoid.ContainsBrace.rhoFun`,
  `PaperLib.SkewBracoid.ContainsBrace.ybeMap`,
  `PaperLib.SkewBracoid.ContainsBrace.isRightNondegenerateYBESolution_ybeMap`:
  Colazzo--Koch--Martin-Lyons--Truman right non-degenerate YBE solutions.
- `PaperLib.SkewBracoid.exists_nontrivial_nonreduced_skewBracoid`: concrete nontrivial witness.
-/

public section

namespace PaperLib

/-! ### 1. Left and Right Non-Degenerate Yang--Baxter Solutions -/

namespace YangBaxter

variable {X : Type*}

/-- A set-theoretic Yang--Baxter solution $r : X \times X \to X \times X$ is **left
non-degenerate** if every left component map $\lambda_x(y) = (r(x, y))_1$ is bijective. -/
@[expose] def IsLeftNondegenerateYBESolution (r : X × X → X × X) : Prop :=
  _root_.YangBaxter.IsYBESolution r ∧ ∀ x : X, Function.Bijective (_root_.YangBaxter.ybeLeft r x)

/-- Definitional equality for `IsLeftNondegenerateYBESolution`. -/
theorem isLeftNondegenerateYBESolution_def (r : X × X → X × X) :
    IsLeftNondegenerateYBESolution r =
      (_root_.YangBaxter.IsYBESolution r ∧
        ∀ x : X, Function.Bijective (_root_.YangBaxter.ybeLeft r x)) := rfl

@[grind =]
theorem isLeftNondegenerateYBESolution_iff (r : X × X → X × X) :
    IsLeftNondegenerateYBESolution r ↔
      _root_.YangBaxter.IsYBESolution r ∧
        ∀ x : X, Function.Bijective (_root_.YangBaxter.ybeLeft r x) := Iff.rfl

/-- A set-theoretic Yang--Baxter solution $r : X \times X \to X \times X$ is **right
non-degenerate** if every right component map $\rho_y(x) = (r(x, y))_2$ is bijective. -/
@[expose] def IsRightNondegenerateYBESolution (r : X × X → X × X) : Prop :=
  _root_.YangBaxter.IsYBESolution r ∧ ∀ y : X, Function.Bijective (_root_.YangBaxter.ybeRight r y)

/-- Definitional equality for `IsRightNondegenerateYBESolution`. -/
theorem isRightNondegenerateYBESolution_def (r : X × X → X × X) :
    IsRightNondegenerateYBESolution r =
      (_root_.YangBaxter.IsYBESolution r ∧
        ∀ y : X, Function.Bijective (_root_.YangBaxter.ybeRight r y)) := rfl

@[grind =]
theorem isRightNondegenerateYBESolution_iff (r : X × X → X × X) :
    IsRightNondegenerateYBESolution r ↔
      _root_.YangBaxter.IsYBESolution r ∧
        ∀ y : X, Function.Bijective (_root_.YangBaxter.ybeRight r y) := Iff.rfl

/-- A map $r : X \times X \to X \times X$ is a non-degenerate Yang--Baxter solution iff it is
both left non-degenerate and right non-degenerate. -/
theorem isNondegenerateYBESolution_iff_left_and_right (r : X × X → X × X) :
    _root_.YangBaxter.IsNondegenerateYBESolution r ↔
      IsLeftNondegenerateYBESolution r ∧ IsRightNondegenerateYBESolution r := by
  simp only [_root_.YangBaxter.isNondegenerateYBESolution_iff, isLeftNondegenerateYBESolution_iff,
    isRightNondegenerateYBESolution_iff]
  tauto

end YangBaxter

/-! ### 2. Skew Bracoids: Definition and Core API -/

/-- A **skew bracoid** (Martin-Lyons--Truman) consists of a multiplicative group $G$, an additive
group $N$, and a transitive left action $\odot : G \to N \to N$ satisfying the **bracoid relation**
$g \odot (\eta + \mu) = (g \odot \eta) - (g \odot 0) + (g \odot \mu)$ for all $g \in G$ and
$\eta, \mu \in N$. -/
class SkewBracoid (G N : Type*) [Group G] [AddGroup N] extends MulAction G N where
  /-- Transitivity of the action of $G$ on $N$. -/
  isPretransitive : MulAction.IsPretransitive G N
  /-- The bracoid relation $g \odot (\eta + \mu) = (g \odot \eta) - (g \odot 0) + (g \odot \mu)$.
  -/
  smul_add : ∀ (g : G) (η μ : N), g • (η + μ) = g • η - g • (0 : N) + g • μ

namespace SkewBracoid

section Basic

variable {G N : Type*} [Group G] [AddGroup N] [SkewBracoid G N]

attribute [instance] SkewBracoid.isPretransitive

/-- The **gamma-function** $\gamma_g(\eta) = -(g \odot 0) + (g \odot \eta)$ of a skew bracoid. -/
@[expose] def gammaFun (g : G) (η : N) : N := -(g • (0 : N)) + g • η

/-- Definitional equality for `gammaFun`. -/
theorem gammaFun_def (g : G) :
    gammaFun (G := G) (N := N) g = fun η ↦ -(g • (0 : N)) + g • η :=
  rfl

@[simp, grind =]
theorem gammaFun_apply (g : G) (η : N) : gammaFun g η = -(g • (0 : N)) + g • η := rfl

/-- Fundamental expansion $g \odot \eta = (g \odot 0) + \gamma_g(\eta)$. -/
theorem smul_eq_smul_zero_add_gammaFun (g : G) (η : N) :
    g • η = g • (0 : N) + gammaFun g η :=
  (add_neg_cancel_left (g • (0 : N)) (g • η)).symm

/-- For every $g \in G$, $\gamma_g$ is additive: $\gamma_g(\eta + \mu) = \gamma_g(\eta) +
\gamma_g(\mu)$. -/
@[grind =]
theorem gammaFun_add (g : G) (η μ : N) : gammaFun g (η + μ) = gammaFun g η + gammaFun g μ := by
  simp only [gammaFun_apply, SkewBracoid.smul_add, sub_eq_add_neg, add_assoc]

/-- At $0 \in N$, $\gamma_g(0) = 0$. -/
@[grind =]
theorem gammaFun_zero_right (g : G) : gammaFun g (0 : N) = 0 := by
  rw [gammaFun_apply, neg_add_cancel]

/-- At $1 \in G$, $\gamma_1(\eta) = \eta$. -/
@[grind =]
theorem gammaFun_one (η : N) : gammaFun (1 : G) η = η := by
  rw [gammaFun_apply, one_smul, one_smul, neg_zero, zero_add]

/-- Composition law for $\gamma$: $\gamma_{g h}(\eta) = \gamma_g(\gamma_h(\eta))$. -/
@[grind =]
theorem gammaFun_mul (g h : G) (η : N) : gammaFun (g * h) η = gammaFun g (gammaFun h η) := by
  have h1 : (g * h) • η = (g * h) • (0 : N) + gammaFun g (gammaFun h η) := by
    calc
      (g * h) • η = g • (h • η) := mul_smul g h η
      _ = g • (h • (0 : N) + gammaFun h η) := by rw [← smul_eq_smul_zero_add_gammaFun]
      _ = g • (h • (0 : N)) - g • (0 : N) + g • gammaFun h η := SkewBracoid.smul_add _ _ _
      _ = (g * h) • (0 : N) + (-(g • (0 : N)) + g • gammaFun h η) := by
        rw [← mul_smul, sub_eq_add_neg, add_assoc]
      _ = (g * h) • (0 : N) + gammaFun g (gammaFun h η) := rfl
  rw [gammaFun_apply, h1, neg_add_cancel_left]

/-- Action of $g$ on $-\eta$: $g \odot (-\eta) = (g \odot 0) - (g \odot \eta) + (g \odot 0)$. -/
theorem smul_neg (g : G) (η : N) : g • (-η) = g • (0 : N) - g • η + g • (0 : N) := by
  have h := SkewBracoid.smul_add g η (-η)
  rw [add_neg_cancel] at h
  have h1 : g • η + (-(g • (0 : N)) + g • (-η)) = g • (0 : N) := by
    simpa only [sub_eq_add_neg, add_assoc] using h.symm
  have h2 : -(g • (0 : N)) + g • (-η) = -(g • η) + g • (0 : N) := eq_neg_add_of_add_eq h1
  rw [← add_neg_cancel_left (g • (0 : N)) (g • (-η)), h2, sub_eq_add_neg, add_assoc]

/-- For each $g \in G$, $\gamma_g$ is an additive automorphism of $(N, +)$. -/
@[expose] def gammaAddAut (g : G) : AddAut N where
  toFun := gammaFun g
  invFun := gammaFun g⁻¹
  left_inv η := by rw [← gammaFun_mul, inv_mul_cancel, gammaFun_one]
  right_inv η := by rw [← gammaFun_mul, mul_inv_cancel, gammaFun_one]
  map_add' := gammaFun_add g

@[simp, grind =]
theorem gammaAddAut_apply (g : G) (η : N) : gammaAddAut g η = -(g • (0 : N)) + g • η := rfl

@[simp, grind =]
theorem gammaAddAut_symm_apply (g : G) (η : N) :
    (gammaAddAut g).symm η = -(g⁻¹ • (0 : N)) + g⁻¹ • η := rfl

/-- The group homomorphism $\gamma : G \to \mathrm{Aut}(N, +)$. -/
@[expose] def gamma : G →* Multiplicative (AddAut N) where
  toFun g := Multiplicative.ofAdd (gammaAddAut g)
  map_one' := by ext η; exact gammaFun_one η
  map_mul' g h := by ext η; exact gammaFun_mul g h η

@[simp, grind =]
theorem gamma_apply (g : G) (η : N) : (gamma g).toAdd η = -(g • (0 : N)) + g • η := rfl

variable (G N) in
/-- The kernel of the action of $G$ on $N$: $\{g \in G \mid \forall \eta \in N,\, g \odot \eta =
\eta\}$. -/
@[expose] def actionKer : Subgroup G where
  carrier := {g : G | ∀ η : N, g • η = η}
  one_mem' η := one_smul G η
  mul_mem' {a b} ha hb η := by rw [mul_smul, hb η, ha η]
  inv_mem' {a} ha η := by
    have h := congrArg (a⁻¹ • ·) (ha η)
    simpa only [inv_smul_smul] using h.symm

@[simp, grind =]
theorem mem_actionKer {g : G} : g ∈ actionKer G N ↔ ∀ η : N, g • η = η := Iff.rfl

/-- The action kernel of a skew bracoid is a normal subgroup of $G$. -/
instance instNormalActionKer : (actionKer G N).Normal where
  conj_mem k hk g η := by
    rw [mul_smul, mul_smul, hk (g⁻¹ • η), smul_inv_smul]

variable (G N) in
/-- A skew bracoid $(G, N)$ is **reduced** (Martin-Lyons--Truman) if the action of $G$ on $N$ is
faithful, i.e., `actionKer G N = ⊥`. -/
@[expose] def IsReduced : Prop := ∀ g : G, (∀ η : N, g • η = η) → g = 1

variable (G N) in
/-- Definitional equality for `IsReduced`. -/
theorem isReduced_def : IsReduced G N = (∀ g : G, (∀ η : N, g • η = η) → g = 1) := rfl

@[simp, grind =]
theorem isReduced_iff_actionKer_eq_bot : IsReduced G N ↔ actionKer G N = ⊥ := by
  constructor
  · intro h
    ext g
    simp only [mem_actionKer, Subgroup.mem_bot]
    exact ⟨h g, fun hg η ↦ hg ▸ one_smul G η⟩
  · intro h g hg
    exact Subgroup.mem_bot.mp (h ▸ mem_actionKer.mpr hg)

/-- Transport a skew bracoid structure along an additive group isomorphism $e : N \simeq_+ N'$,
defining $g \odot' \eta' = e(g \odot e^{-1}(\eta'))$. -/
@[expose, instance_reducible] def transportAddEquiv {N' : Type*} [AddGroup N'] (e : N ≃+ N') :
    SkewBracoid G N' where
  smul g η' := e (g • e.symm η')
  one_smul η' := by
    change e ((1 : G) • e.symm η') = η'
    rw [one_smul, AddEquiv.apply_symm_apply]
  mul_smul g h η' := by
    change e ((g * h) • e.symm η') = e (g • e.symm (e (h • e.symm η')))
    rw [AddEquiv.symm_apply_apply, mul_smul]
  isPretransitive := @MulAction.IsPretransitive.mk G N' ⟨fun g η' ↦ e (g • e.symm η')⟩
    fun x y ↦ by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (e.symm x) (e.symm y)
      refine ⟨g, ?_⟩
      change e (g • e.symm x) = y
      rw [hg, AddEquiv.apply_symm_apply]
  smul_add g η' μ' := by
    change e (g • e.symm (η' + μ')) =
      e (g • e.symm η') - e (g • e.symm 0) + e (g • e.symm μ')
    rw [e.symm.map_add, e.symm.map_zero, SkewBracoid.smul_add, e.map_add, e.map_sub]

/-- Every skew left brace $(A, +, \cdot)$ is canonically a reduced skew bracoid via left
multiplication of $(A, \cdot)$ on $(A, +)$. -/
@[expose, instance_reducible] def ofSkewLeftBrace (A : Type*) [SkewLeftBrace A] :
    SkewBracoid A A where
  smul := (· * ·)
  one_smul := one_mul
  mul_smul := mul_assoc
  isPretransitive := ⟨fun x y ↦ ⟨y * x⁻¹, inv_mul_cancel_right y x⟩⟩
  smul_add g η μ := by
    change g * (η + μ) = g * η - g * 0 + g * μ
    rw [SkewLeftBrace.mul_add, SkewLeftBrace.mul_zero]

/-- The skew bracoid associated to a skew left brace is always reduced. -/
theorem isReduced_ofSkewLeftBrace (A : Type*) [SkewLeftBrace A] :
    @IsReduced A A _ _ (ofSkewLeftBrace A) := by
  intro g hg
  have h0 := hg 0
  change g * (0 : A) = 0 at h0
  rw [SkewLeftBrace.mul_zero, ← SkewLeftBrace.one_eq_zero] at h0
  exact h0

end Basic

/-! ### 3. Quotient Skew Bracoids from Strong Left Ideals (Martin-Lyons--Truman Prop. 2.4) -/

section StrongLeftIdeal

variable {B : Type*} [SkewLeftBrace B]

/-- Additive coset equivalence relation on $B$ modulo a strong left ideal $S$, agreeing with both
$(B, +)$ left cosets (`-a + b ∈ S`) and $(B, \cdot)$ left cosets (`a⁻¹ * b ∈ S`). -/
abbrev strongLeftIdealSetoid (S : SkewLeftBrace.Subbrace B) : Setoid B :=
  QuotientAddGroup.leftRel S.toAddSubgroup

/-- Additive coset criterion for `strongLeftIdealSetoid`: $a \sim b \iff -a + b \in S$. -/
theorem strongLeftIdealSetoid_rel (S : SkewLeftBrace.Subbrace B) (a b : B) :
    strongLeftIdealSetoid S a b ↔ -a + b ∈ S :=
  QuotientAddGroup.leftRel_apply

/-- Multiplicative coset criterion for `strongLeftIdealSetoid` when $S$ is a strong left ideal:
$a \sim b \iff a^{-1} b \in S$. -/
theorem strongLeftIdealSetoid_rel_inv_mul {S : SkewLeftBrace.Subbrace B}
    (hS : S.IsStrongLeftIdeal) (a b : B) :
    strongLeftIdealSetoid S a b ↔ a⁻¹ * b ∈ S := by
  rw [strongLeftIdealSetoid_rel, SkewLeftBrace.Subbrace.inv_mul_mem_iff_neg_add_mem hS.isLeftIdeal]

/-- Carrier type for the Martin-Lyons--Truman skew bracoid $(B, \cdot, B/S, +, \odot)$
constructed from a strong left ideal $S$ of a skew left brace $B$. -/
structure StrongLeftIdealQuotient (S : SkewLeftBrace.Subbrace B) (hS : S.IsStrongLeftIdeal) where
  /-- Wrap a quotient element of $B / S_+$. -/
  ofQuot ::
  /-- Underlying additive coset in $B / S_+$. -/
  toQuot : B ⧸ S.toAddSubgroup

namespace StrongLeftIdealQuotient

variable {S : SkewLeftBrace.Subbrace B} {hS : S.IsStrongLeftIdeal}

@[ext]
theorem ext {x y : StrongLeftIdealQuotient S hS} (h : x.toQuot = y.toQuot) : x = y := by
  cases x; cases y; cases h; rfl

/-- Canonical quotient projection $B \to B / S_+$. -/
@[expose] def mk (S : SkewLeftBrace.Subbrace B) (hS : S.IsStrongLeftIdeal) (b : B) :
    StrongLeftIdealQuotient S hS :=
  ⟨QuotientAddGroup.mk b⟩

/-- The quotient projection `mk S hS` is surjective. -/
theorem mk_surjective : Function.Surjective (mk S hS) := by
  rintro ⟨q⟩
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact ⟨b, rfl⟩

/-- Equality of cosets in `StrongLeftIdealQuotient S hS`: $a + S = b + S \iff -a + b \in S$. -/
theorem mk_eq_iff (a b : B) : mk S hS a = mk S hS b ↔ -a + b ∈ S := by
  constructor
  · intro h
    have hq : (QuotientAddGroup.mk a : B ⧸ S.toAddSubgroup) = QuotientAddGroup.mk b :=
      congrArg toQuot h
    exact QuotientAddGroup.eq.mp hq
  · intro h
    exact ext (QuotientAddGroup.eq.mpr h)

/-- Multiplicative coset equality criterion: $a + S = b + S \iff a^{-1} b \in S$. -/
theorem mk_eq_iff_inv_mul (a b : B) : mk S hS a = mk S hS b ↔ a⁻¹ * b ∈ S := by
  rw [mk_eq_iff, SkewLeftBrace.Subbrace.inv_mul_mem_iff_neg_add_mem hS.isLeftIdeal]

/-- Additive group structure on $B / S_+$ inherited from `QuotientAddGroup` via
`hS.addNormal`. -/
instance instAddGroup : AddGroup (StrongLeftIdealQuotient S hS) :=
  let _ : S.toAddSubgroup.Normal := hS.addNormal
  { zero := ⟨0⟩
    add x y := ⟨x.toQuot + y.toQuot⟩
    neg x := ⟨-x.toQuot⟩
    sub x y := ⟨x.toQuot - y.toQuot⟩
    nsmul n x := ⟨n • x.toQuot⟩
    zsmul n x := ⟨n • x.toQuot⟩
    add_assoc x y z := ext (add_assoc x.toQuot y.toQuot z.toQuot)
    zero_add x := ext (zero_add x.toQuot)
    add_zero x := ext (add_zero x.toQuot)
    neg_add_cancel x := ext (neg_add_cancel x.toQuot)
    sub_eq_add_neg x y := ext (sub_eq_add_neg x.toQuot y.toQuot)
    nsmul_zero x := ext (zero_nsmul x.toQuot)
    nsmul_succ n x := ext (succ_nsmul x.toQuot n)
    zsmul_zero' x := ext (zero_zsmul x.toQuot)
    zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toQuot)
    zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toQuot) }

@[simp, grind =]
theorem mk_zero : mk S hS 0 = 0 := rfl

@[simp, grind =]
theorem mk_add (a b : B) : mk S hS (a + b) = mk S hS a + mk S hS b := rfl

@[simp, grind =]
theorem mk_neg (a : B) : mk S hS (-a) = -mk S hS a := rfl

@[simp, grind =]
theorem mk_sub (a b : B) : mk S hS (a - b) = mk S hS a - mk S hS b := rfl

/-- Left action $b \odot (c + S) = (b \cdot c) + S$ of $(B, \cdot)$ on $B / S_+$. -/
instance instMulAction : MulAction B (StrongLeftIdealQuotient S hS) where
  smul b x :=
    ⟨Quotient.liftOn x.toQuot (fun c ↦ (QuotientAddGroup.mk (b * c) : B ⧸ S.toAddSubgroup))
      fun c₁ c₂ hrel ↦ QuotientAddGroup.eq.mpr <| by
        have h1 : c₁⁻¹ * c₂ ∈ S :=
          (SkewLeftBrace.Subbrace.inv_mul_mem_iff_neg_add_mem hS.isLeftIdeal).mpr
            (QuotientAddGroup.leftRel_apply.mp hrel)
        have h2 : (b * c₁)⁻¹ * (b * c₂) = c₁⁻¹ * c₂ := by group
        exact (SkewLeftBrace.Subbrace.inv_mul_mem_iff_neg_add_mem hS.isLeftIdeal).mp
          (h2 ▸ h1)⟩
  one_smul x := by
    rcases x with ⟨q⟩
    refine Quotient.inductionOn q fun c ↦ ext ?_
    change (QuotientAddGroup.mk (1 * c) : B ⧸ S.toAddSubgroup) = QuotientAddGroup.mk c
    rw [one_mul]
  mul_smul a b x := by
    rcases x with ⟨q⟩
    refine Quotient.inductionOn q fun c ↦ ext ?_
    change (QuotientAddGroup.mk (a * b * c) : B ⧸ S.toAddSubgroup) =
      QuotientAddGroup.mk (a * (b * c))
    rw [mul_assoc]

@[simp, grind =]
theorem smul_mk (b c : B) : b • mk S hS c = mk S hS (b * c) := rfl

/-- Martin-Lyons--Truman quotient construction: for any strong left ideal $S$ of a skew left brace
$B$, $(B, \cdot, B / S_+, +, \odot)$ is a skew bracoid under $b \odot (c + S) = (b \cdot c) + S$.
-/
instance instSkewBracoid : SkewBracoid B (StrongLeftIdealQuotient S hS) where
  isPretransitive := ⟨fun x y ↦ by
    obtain ⟨a, rfl⟩ := mk_surjective x
    obtain ⟨b, rfl⟩ := mk_surjective y
    exact ⟨b * a⁻¹, by rw [smul_mk, inv_mul_cancel_right]⟩⟩
  smul_add g x y := by
    obtain ⟨a, rfl⟩ := mk_surjective x
    obtain ⟨b, rfl⟩ := mk_surjective y
    rw [← mk_add, smul_mk, smul_mk, smul_mk, ← mk_zero, smul_mk, ← mk_sub, ← mk_add,
      SkewLeftBrace.mul_add, SkewLeftBrace.mul_zero]

/-- Characterization of the action kernel of `StrongLeftIdealQuotient S hS`: $g$ acts trivially
on $B / S_+$ iff $c^{-1} g c \in S$ for all $c \in B$. -/
theorem mem_actionKer_iff (g : B) :
    g ∈ actionKer B (StrongLeftIdealQuotient S hS) ↔ ∀ c : B, c⁻¹ * g * c ∈ S := by
  rw [mem_actionKer]
  constructor
  · intro hg c
    have h := hg (mk S hS c)
    rw [smul_mk, mk_eq_iff_inv_mul] at h
    have heq : c⁻¹ * g * c = ((g * c)⁻¹ * c)⁻¹ := by group
    exact heq ▸ S.inv_mem' h
  · intro hg x
    obtain ⟨c, rfl⟩ := mk_surjective x
    rw [smul_mk, mk_eq_iff_inv_mul]
    have heq : (g * c)⁻¹ * c = (c⁻¹ * g * c)⁻¹ := by group
    exact heq ▸ S.inv_mem' (hg c)

/-- If $S$ is a two-sided ideal of $B$, then every element of $S$ acts trivially on
`StrongLeftIdealQuotient S hS`, so the action kernel equals `S.toSubgroup`. -/
theorem actionKer_eq_toSubgroup_of_isIdeal (hI : S.IsIdeal) :
    actionKer B (StrongLeftIdealQuotient S hS) = S.toSubgroup := by
  ext g
  rw [mem_actionKer_iff, SkewLeftBrace.Subbrace.mem_toSubgroup]
  constructor
  · intro hg
    have h1 := hg 1
    simpa only [inv_one, one_mul, mul_one] using h1
  · intro hg c
    have h1 := hI.2.conj_mem g hg c⁻¹
    rw [SkewLeftBrace.Subbrace.mem_toSubgroup, inv_inv] at h1
    exact h1

/-- If $S$ is a nontrivial two-sided ideal of $B$, then the quotient bracoid
`StrongLeftIdealQuotient S hS` is not reduced. -/
theorem not_isReduced_of_isIdeal_of_ne_bot (hI : S.IsIdeal) (hne : S ≠ ⊥) :
    ¬ IsReduced B (StrongLeftIdealQuotient S hS) := by
  rw [isReduced_iff_actionKer_eq_bot, actionKer_eq_toSubgroup_of_isIdeal hI]
  intro hbot
  apply hne
  ext x
  rw [SkewLeftBrace.Subbrace.mem_bot, ← SkewLeftBrace.one_eq_zero,
    ← Subgroup.mem_bot (G := B), ← hbot, SkewLeftBrace.Subbrace.mem_toSubgroup]

/-- $S$ is a two-sided ideal of $B$ if and only if `S.toSubgroup` lies in the action kernel of
`StrongLeftIdealQuotient S hS`. -/
theorem isIdeal_iff_toSubgroup_le_actionKer :
    S.IsIdeal ↔ S.toSubgroup ≤ actionKer B (StrongLeftIdealQuotient S hS) := by
  rw [SkewLeftBrace.Subbrace.isIdeal_iff]
  constructor
  · intro hI
    rw [actionKer_eq_toSubgroup_of_isIdeal hI]
  · intro hle
    refine ⟨hS, ⟨fun n hn g ↦ ?_⟩⟩
    have h := (mem_actionKer_iff n).mp (hle hn) g⁻¹
    rw [SkewLeftBrace.Subbrace.mem_toSubgroup]
    simpa only [inv_inv] using h

end StrongLeftIdealQuotient

end StrongLeftIdeal

/-! ### 4. Skew Bracoids Containing a Brace and Yang--Baxter Solutions -/

section ContainsBraceYBE

/-- A skew bracoid $(G, N)$ **contains a skew brace** (Colazzo--Koch--Martin-Lyons--Truman) via a
subgroup $K \le G$ if the orbit map $k \mapsto k \odot 0$ from $K$ to $N$ is bijective
(equivalently, $K$ acts regularly on $N$). -/
structure ContainsBrace (G N : Type*) [Group G] [AddGroup N] [SkewBracoid G N] where
  /-- The subgroup $K \le G$ acting regularly on $N$. -/
  sub : Subgroup G
  /-- Bijectivity of the orbit map $k \mapsto k \odot 0$ from $K$ to $N$. -/
  bijective_orbit : Function.Bijective (fun k : sub ↦ (k : G) • (0 : N))

namespace ContainsBrace

variable {G N : Type*} [Group G] [AddGroup N] [SkewBracoid G N]
variable (C : ContainsBrace G N)

/-- Equivalence $K \simeq N$ given by $k \mapsto k \odot 0$. -/
@[expose] noncomputable def orbitEquiv : C.sub ≃ N :=
  Equiv.ofBijective (fun k : C.sub ↦ (k : G) • (0 : N)) C.bijective_orbit

@[simp, grind =]
theorem orbitEquiv_apply (k : C.sub) : C.orbitEquiv k = (k : G) • (0 : N) := rfl

/-- Section map $\iota : N \to G$ sending $\eta \in N$ to the unique element $k \in K \le G$
with $k \odot 0 = \eta$. -/
@[expose] noncomputable def sectionFun (η : N) : G := (C.orbitEquiv.symm η : G)

/-- Every value of `sectionFun` lies in the regularly acting subgroup `C.sub`. -/
theorem sectionFun_mem (η : N) : C.sectionFun η ∈ C.sub := (C.orbitEquiv.symm η).2

/-- Fundamental property of the section map: $\iota(\eta) \odot 0 = \eta$. -/
@[simp, grind =]
theorem sectionFun_smul_zero (η : N) : C.sectionFun η • (0 : N) = η :=
  C.orbitEquiv.apply_symm_apply η

/-- Uniqueness of the section map on $K$: if $k \in K$, then $\iota(k \odot 0) = k$. -/
theorem sectionFun_smul_zero_of_mem {k : G} (hk : k ∈ C.sub) :
    C.sectionFun (k • (0 : N)) = k := by
  have h : C.orbitEquiv.symm (C.orbitEquiv ⟨k, hk⟩) = ⟨k, hk⟩ :=
    C.orbitEquiv.symm_apply_apply ⟨k, hk⟩
  exact congrArg Subtype.val h

/-- Uniqueness characterization: for $k \in K$ and $\eta \in N$, $k \odot 0 = \eta \iff k =
\iota(\eta)$. -/
theorem eq_sectionFun_iff {k : G} (hk : k ∈ C.sub) {η : N} :
    k • (0 : N) = η ↔ k = C.sectionFun η := by
  constructor
  · intro h; rw [← h, C.sectionFun_smul_zero_of_mem hk]
  · intro h; rw [h, C.sectionFun_smul_zero]

@[simp, grind =]
theorem sectionFun_zero : C.sectionFun (0 : N) = 1 := by
  have h : (1 : G) • (0 : N) = 0 := one_smul G 0
  exact ((C.eq_sectionFun_iff C.sub.one_mem).mp h).symm

/-- The left map $\lambda_x(y) = \iota(\gamma_x(y \odot 0)) = \iota(-(x \odot 0) +
(x \odot (y \odot 0)))$ of the associated Yang--Baxter solution
(Colazzo--Koch--Martin-Lyons--Truman). -/
@[expose] noncomputable def lambdaFun (x y : G) : G :=
  C.sectionFun (gammaFun x (y • (0 : N)))

@[grind =]
theorem lambdaFun_apply (x y : G) :
    C.lambdaFun x y = C.sectionFun (gammaFun x (y • (0 : N))) := rfl

/-- The right map $\rho_y(x) = (\lambda_x(y))^{-1} \cdot x \cdot y$ of the associated
Yang--Baxter solution. -/
@[expose] noncomputable def rhoFun (y x : G) : G :=
  (C.lambdaFun x y)⁻¹ * x * y

@[grind =]
theorem rhoFun_apply (y x : G) :
    C.rhoFun y x = (C.lambdaFun x y)⁻¹ * x * y := rfl

/-- The set-theoretic Yang--Baxter map $R(x, y) = (\lambda_x(y), \rho_y(x))$ on $G \times G$. -/
@[expose] noncomputable def ybeMap (p : G × G) : G × G :=
  (C.lambdaFun p.1 p.2, C.rhoFun p.2 p.1)

@[simp, grind =]
theorem ybeMap_apply (x y : G) : C.ybeMap (x, y) = (C.lambdaFun x y, C.rhoFun y x) := rfl

@[simp, grind =]
theorem ybeLeft_ybeMap (x y : G) : _root_.YangBaxter.ybeLeft C.ybeMap x y = C.lambdaFun x y := rfl

@[simp, grind =]
theorem ybeRight_ybeMap (y x : G) : _root_.YangBaxter.ybeRight C.ybeMap y x = C.rhoFun y x := rfl

/-- Every value of `lambdaFun` lies in `C.sub`. -/
theorem lambdaFun_mem (x y : G) : C.lambdaFun x y ∈ C.sub :=
  C.sectionFun_mem _

/-- Action of $\lambda_x(y)$ on $0$: $\lambda_x(y) \odot 0 = \gamma_x(y \odot 0)$. -/
@[simp, grind =]
theorem lambdaFun_smul_zero (x y : G) :
    C.lambdaFun x y • (0 : N) = gammaFun x (y • (0 : N)) :=
  C.sectionFun_smul_zero _

/-- At $y = 1$, $\lambda_x(1) = 1$. -/
@[simp, grind =]
theorem lambdaFun_one_right (x : G) : C.lambdaFun x 1 = 1 := by
  rw [lambdaFun, one_smul, gammaFun_zero_right, C.sectionFun_zero]

/-- Key factorization identity: $\lambda_x(y) \cdot \rho_y(x) = x \cdot y$. -/
theorem lambdaFun_mul_rhoFun (x y : G) : C.lambdaFun x y * C.rhoFun y x = x * y := by
  rw [rhoFun, ← mul_assoc, mul_inv_cancel_left]

/-- At $y = 1$, $\rho_1(x) = x$. -/
@[simp, grind =]
theorem rhoFun_one (x : G) : C.rhoFun 1 x = x := by
  rw [rhoFun, C.lambdaFun_one_right, inv_one, one_mul, mul_one]

/-- Left action law for $\lambda$: $\lambda_{x y}(z) = \lambda_x(\lambda_y(z))$. -/
theorem lambdaFun_mul_left (x y z : G) :
    C.lambdaFun (x * y) z = C.lambdaFun x (C.lambdaFun y z) := by
  rw [lambdaFun, lambdaFun, C.lambdaFun_smul_zero, gammaFun_mul]

/-- Right multiplicative interaction law:
$\lambda_x(y \cdot z) = \lambda_x(y) \cdot \lambda_{\rho_y(x)}(z)$. -/
theorem lambdaFun_mul_right (x y z : G) :
    C.lambdaFun x (y * z) = C.lambdaFun x y * C.lambdaFun (C.rhoFun y x) z := by
  have hmem : C.lambdaFun x y * C.lambdaFun (C.rhoFun y x) z ∈ C.sub :=
    C.sub.mul_mem (C.lambdaFun_mem x y) (C.lambdaFun_mem _ z)
  symm
  rw [lambdaFun]
  change C.lambdaFun x y * C.lambdaFun (C.rhoFun y x) z =
    C.sectionFun (gammaFun x ((y * z) • (0 : N)))
  rw [← C.eq_sectionFun_iff hmem]
  calc
    (C.lambdaFun x y * C.lambdaFun (C.rhoFun y x) z) • (0 : N)
        = C.lambdaFun x y • (C.lambdaFun (C.rhoFun y x) z • (0 : N)) := mul_smul _ _ _
    _ = C.lambdaFun x y • (0 : N) +
          gammaFun (C.lambdaFun x y) (C.lambdaFun (C.rhoFun y x) z • 0) :=
      smul_eq_smul_zero_add_gammaFun _ _
    _ = gammaFun x (y • (0 : N)) +
          gammaFun (C.lambdaFun x y) (gammaFun (C.rhoFun y x) (z • 0)) := by
      rw [C.lambdaFun_smul_zero, C.lambdaFun_smul_zero]
    _ = gammaFun x (y • (0 : N)) +
          gammaFun (C.lambdaFun x y * C.rhoFun y x) (z • (0 : N)) := by
      rw [← gammaFun_mul]
    _ = gammaFun x (y • (0 : N)) + gammaFun (x * y) (z • (0 : N)) := by
      rw [C.lambdaFun_mul_rhoFun]
    _ = gammaFun x (y • (0 : N)) + gammaFun x (gammaFun y (z • (0 : N))) := by
      rw [gammaFun_mul]
    _ = gammaFun x (y • (0 : N) + gammaFun y (z • (0 : N))) := (gammaFun_add _ _ _).symm
    _ = gammaFun x (y • (z • (0 : N))) := by rw [← smul_eq_smul_zero_add_gammaFun]
    _ = gammaFun x ((y * z) • (0 : N)) := by rw [mul_smul]

/-- Anti-action law for $\rho$: $\rho_{y z}(x) = \rho_z(\rho_y(x))$. -/
theorem rhoFun_mul (x y z : G) : C.rhoFun (y * z) x = C.rhoFun z (C.rhoFun y x) := by
  apply mul_left_cancel (a := C.lambdaFun x (y * z))
  calc
    C.lambdaFun x (y * z) * C.rhoFun (y * z) x = x * (y * z) := C.lambdaFun_mul_rhoFun x (y * z)
    _ = (x * y) * z := (mul_assoc x y z).symm
    _ = (C.lambdaFun x y * C.rhoFun y x) * z := by rw [C.lambdaFun_mul_rhoFun]
    _ = C.lambdaFun x y * (C.rhoFun y x * z) := mul_assoc _ _ _
    _ = C.lambdaFun x y * (C.lambdaFun (C.rhoFun y x) z * C.rhoFun z (C.rhoFun y x)) := by
      rw [C.lambdaFun_mul_rhoFun]
    _ = (C.lambdaFun x y * C.lambdaFun (C.rhoFun y x) z) * C.rhoFun z (C.rhoFun y x) :=
      (mul_assoc _ _ _).symm
    _ = C.lambdaFun x (y * z) * C.rhoFun z (C.rhoFun y x) := by rw [← C.lambdaFun_mul_right]

/-- Each right translation $\rho_y$ is bijective with inverse $\rho_{y^{-1}}$. -/
theorem bijective_rhoFun (y : G) : Function.Bijective (C.rhoFun y) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨C.rhoFun y⁻¹, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← C.rhoFun_mul, mul_inv_cancel, C.rhoFun_one]
  · rw [← C.rhoFun_mul, inv_mul_cancel, C.rhoFun_one]

/-- Colazzo--Koch--Martin-Lyons--Truman construction: every skew bracoid $(G, N)$ containing a skew
brace yields a set-theoretic solution of the Yang--Baxter equation on $G$. -/
theorem isYBESolution_ybeMap : _root_.YangBaxter.IsYBESolution C.ybeMap := by
  rw [_root_.YangBaxter.isYBESolution_iff_forall]
  intro x y z
  simp only [_root_.YangBaxter.map12_apply, _root_.YangBaxter.map23_apply, ybeMap_apply,
    Prod.mk.injEq]
  have h1 : C.lambdaFun (C.lambdaFun x y) (C.lambdaFun (C.rhoFun y x) z) =
      C.lambdaFun x (C.lambdaFun y z) := by
    rw [← C.lambdaFun_mul_left, C.lambdaFun_mul_rhoFun, C.lambdaFun_mul_left]
  have h3 : C.rhoFun z (C.rhoFun y x) =
      C.rhoFun (C.rhoFun z y) (C.rhoFun (C.lambdaFun y z) x) := by
    rw [← C.rhoFun_mul, ← C.rhoFun_mul, C.lambdaFun_mul_rhoFun]
  have h2 : C.rhoFun (C.lambdaFun (C.rhoFun y x) z) (C.lambdaFun x y) =
      C.lambdaFun (C.rhoFun (C.lambdaFun y z) x) (C.rhoFun z y) := by
    apply mul_left_cancel (a := C.lambdaFun x (C.lambdaFun y z))
    apply mul_right_cancel (b := C.rhoFun z (C.rhoFun y x))
    calc
      C.lambdaFun x (C.lambdaFun y z) * C.rhoFun (C.lambdaFun (C.rhoFun y x) z) (C.lambdaFun x y) *
          C.rhoFun z (C.rhoFun y x)
          = C.lambdaFun (C.lambdaFun x y) (C.lambdaFun (C.rhoFun y x) z) *
              C.rhoFun (C.lambdaFun (C.rhoFun y x) z) (C.lambdaFun x y) *
              C.rhoFun z (C.rhoFun y x) := by rw [← h1]
      _ = C.lambdaFun x y * C.lambdaFun (C.rhoFun y x) z * C.rhoFun z (C.rhoFun y x) := by
        rw [C.lambdaFun_mul_rhoFun]
      _ = C.lambdaFun x y * (C.lambdaFun (C.rhoFun y x) z * C.rhoFun z (C.rhoFun y x)) := by
        rw [mul_assoc]
      _ = C.lambdaFun x y * (C.rhoFun y x * z) := by rw [C.lambdaFun_mul_rhoFun]
      _ = x * y * z := by rw [← mul_assoc, C.lambdaFun_mul_rhoFun]
      _ = x * (y * z) := by rw [mul_assoc]
      _ = x * (C.lambdaFun y z * C.rhoFun z y) := by rw [C.lambdaFun_mul_rhoFun]
      _ = (x * C.lambdaFun y z) * C.rhoFun z y := by rw [mul_assoc]
      _ = (C.lambdaFun x (C.lambdaFun y z) * C.rhoFun (C.lambdaFun y z) x) * C.rhoFun z y := by
        rw [C.lambdaFun_mul_rhoFun]
      _ = C.lambdaFun x (C.lambdaFun y z) *
            (C.rhoFun (C.lambdaFun y z) x * C.rhoFun z y) := by rw [mul_assoc]
      _ = C.lambdaFun x (C.lambdaFun y z) *
            (C.lambdaFun (C.rhoFun (C.lambdaFun y z) x) (C.rhoFun z y) *
              C.rhoFun (C.rhoFun z y) (C.rhoFun (C.lambdaFun y z) x)) := by
        rw [C.lambdaFun_mul_rhoFun]
      _ = C.lambdaFun x (C.lambdaFun y z) *
            C.lambdaFun (C.rhoFun (C.lambdaFun y z) x) (C.rhoFun z y) *
            C.rhoFun z (C.rhoFun y x) := by rw [← h3, mul_assoc]
  exact ⟨h1, h2, h3⟩

/-- The Yang--Baxter solution associated to any skew bracoid containing a skew brace is right
non-degenerate. -/
theorem isRightNondegenerateYBESolution_ybeMap :
    PaperLib.YangBaxter.IsRightNondegenerateYBESolution C.ybeMap :=
  ⟨C.isYBESolution_ybeMap, C.bijective_rhoFun⟩

end ContainsBrace

end ContainsBraceYBE

/-! ### 5. Concrete Nontrivial Witness -/

section Witnesses

/-- There exists a nontrivial, non-reduced skew bracoid (witnessed by
$G = \mathrm{Perm}(\mathrm{Fin}\, 3)$ acting on $N = \mathrm{ZMod}\, 2$ via the sign
homomorphism). -/
theorem exists_nontrivial_nonreduced_skewBracoid :
    ∃ (G N : Type) (_ : Group G) (_ : AddGroup N) (_ : SkewBracoid G N),
      Nontrivial G ∧ Nontrivial N ∧ ¬ IsReduced G N := by
  have hsgn_mul : ∀ σ τ : Equiv.Perm (Fin 3),
      (if Equiv.Perm.sign (σ * τ) = 1 then (0 : ZMod 2) else 1) =
      (if Equiv.Perm.sign σ = 1 then 0 else 1) +
        (if Equiv.Perm.sign τ = 1 then 0 else 1) := by
    intro σ τ
    rw [map_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h2 | h2 <;>
    · rw [h1, h2]; decide
  let m : MulAction (Equiv.Perm (Fin 3)) (ZMod 2) :=
    { smul := fun σ x ↦ (if Equiv.Perm.sign σ = 1 then (0 : ZMod 2) else 1) + x
      one_smul := fun x ↦ by
        change (if Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = 1 then (0 : ZMod 2) else 1) + x = x
        simp
      mul_smul := fun σ τ x ↦ by
        change (if Equiv.Perm.sign (σ * τ) = 1 then (0 : ZMod 2) else 1) + x =
          (if Equiv.Perm.sign σ = 1 then (0 : ZMod 2) else 1) +
            ((if Equiv.Perm.sign τ = 1 then (0 : ZMod 2) else 1) + x)
        rw [hsgn_mul, add_assoc] }
  let instSB : SkewBracoid (Equiv.Perm (Fin 3)) (ZMod 2) :=
    { toMulAction := m
      isPretransitive := @MulAction.IsPretransitive.mk (Equiv.Perm (Fin 3)) (ZMod 2) m.toSMul
        fun x y ↦ by
          by_cases h : x = y
          · refine ⟨1, ?_⟩
            change (if Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = 1 then (0 : ZMod 2) else 1) +
              x = y
            simp [h]
          · refine ⟨Equiv.swap (0 : Fin 3) 1, ?_⟩
            have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 :=
              Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)
            change (if Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = 1 then (0 : ZMod 2) else 1) +
              x = y
            rw [hsign]
            change (1 : ZMod 2) + x = y
            revert x y h
            decide
      smul_add := fun σ η μ ↦ by
        change (if Equiv.Perm.sign σ = 1 then (0 : ZMod 2) else 1) + (η + μ) =
          (if Equiv.Perm.sign σ = 1 then (0 : ZMod 2) else 1) + η -
            ((if Equiv.Perm.sign σ = 1 then (0 : ZMod 2) else 1) + 0) +
            ((if Equiv.Perm.sign σ = 1 then (0 : ZMod 2) else 1) + μ)
        abel }
  refine ⟨Equiv.Perm (Fin 3), ZMod 2, inferInstance, inferInstance, instSB,
    inferInstance, inferInstance, ?_⟩
  intro hred
  have h3cycle : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) = 1 := by
    apply hred
    intro η
    change (if Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 *
      Equiv.swap (1 : Fin 3) 2) = 1 then (0 : ZMod 2) else 1) + η = η
    have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) = 1 := by
      rw [map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
      norm_num
    simp [hs]
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h3cycle
  revert h0
  decide

end Witnesses

end SkewBracoid

end PaperLib
