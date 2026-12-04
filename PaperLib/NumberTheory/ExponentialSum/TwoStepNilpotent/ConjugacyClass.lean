module

public import PaperLib.NumberTheory.ExponentialSum.TwoStepNilpotent.CommutatorPairing

/-!
# Centralizer Quotients, Conjugacy Cosets, and Heisenberg Symplectic Pairing

In a two-step nilpotent group $G$, for each $x \in G$, the left commutator map
$\gamma_x : y \mapsto [x, y]$ is a group homomorphism $G \to [G, G]$ whose kernel equals the
centralizer $C_G(x) = \mathrm{centralizer}\,\{x\}$. Consequently every singleton centralizer is a
normal subgroup of $G$, the quotient $G / C_G(x)$ embeds injectively into $[G, G]$, and the
conjugacy class $\mathrm{Cl}_G(x) = \{y x y^{-1} \mid y \in G\}$ equals the right coset
$\{c x \mid c \in \mathrm{im}(\gamma_x)\}$ of the subgroup $\mathrm{im}(\gamma_x) \le [G, G]$.
Right translation gives a constructive bijection $\mathrm{Cl}_G(x) \simeq \mathrm{im}(\gamma_x)$,
yielding $|\mathrm{Cl}_G(x)|_{\mathrm{card}} = [G : C_G(x)]$ and divisibility of
$|\mathrm{Cl}_G(x)|_{\mathrm{card}}$ into $|[G, G]|_{\mathrm{card}}$ (with strict positivity
whenever $[G, G]$ is finite).

Over any associative unital ring $R$, we identify
`Additive ↥(commutator (TauCeti.HeisenbergGroup R))` with $(R, +)$ via the $z$-coordinate and
evaluate both `abelianizationCommutatorPairing` and `centerCommutatorPairing` on
`TauCeti.HeisenbergGroup R` as the standard symplectic form
$((x_1, y_1), (x_2, y_2)) \mapsto x_1 y_2 - x_2 y_1$, providing nontrivial non-abelian witnesses
alongside abelian witnesses on `Multiplicative ℤ`. All results in this module are proved under
standard Lean axioms.

## Main declarations

- `PaperLib.Group.IsTwoStepNilpotent.commutatorHomLeft`,
  `PaperLib.Group.IsTwoStepNilpotent.ker_commutatorHomLeft`,
  `PaperLib.Group.IsTwoStepNilpotent.normal_centralizer_singleton`,
  `PaperLib.Group.IsTwoStepNilpotent.quotientCentralizerHom`,
  `PaperLib.Group.IsTwoStepNilpotent.quotientCentralizerHom_injective`: left commutator homomorphism
  $\gamma_x : G \to [G, G]$, normal singleton centralizer, and injective embedding
  $G / C_G(x) \hookrightarrow [G, G]$.
- `PaperLib.Group.IsTwoStepNilpotent.conjugatesOf_eq_range_commutatorHomLeft_mul`,
  `PaperLib.Group.IsTwoStepNilpotent.conjugatesOfEquivRange`,
  `PaperLib.Group.IsTwoStepNilpotent.card_conjugatesOf_eq_index_centralizer`,
  `PaperLib.Group.IsTwoStepNilpotent.finite_conjugatesOf_of_finite_commutator`,
  `PaperLib.Group.IsTwoStepNilpotent.card_conjugatesOf_dvd_card_commutator`,
  `PaperLib.Group.IsTwoStepNilpotent.card_conjugatesOf_pos_and_dvd_card_commutator`: affine coset
  characterization, constructive bijection, and cardinality/divisibility laws for conjugacy
  classes.
- `PaperLib.HeisenbergGroup.zAxisAddEquiv`,
  `PaperLib.HeisenbergGroup.zAxisAddEquiv_abelianizationCommutatorPairing`,
  `PaperLib.HeisenbergGroup.zAxisAddEquiv_centerCommutatorPairing`,
  `PaperLib.HeisenbergGroup.abelianizationCommutatorPairing_ne_zero`,
  `PaperLib.HeisenbergGroup.centralizer_mk_one_zero_zero_ne_top`,
  `PaperLib.Group.IsTwoStepNilpotent.commutatorHomLeft_mul_int_eq_one_and_centralizer_eq_top`:
  explicit symplectic evaluation of the commutator pairing on `TauCeti.HeisenbergGroup R` and
  nontrivial witnesses.

## References

- Derek J. S. Robinson, *A Course in the Theory of Groups*, Springer, 1996,
  DOI `10.1007/978-1-4419-8594-1`.
- Joseph J. Rotman, *An Introduction to the Theory of Groups*, Springer, 1995,
  DOI `10.1007/978-1-4612-4176-8`.
- P. Hall, *A Contribution to the Theory of Groups of Prime-Power Order*, Proceedings of the London
  Mathematical Society (1934), DOI `10.1112/plms/s2-36.1.29`.
- Patrick Eberlein, *Geometry of 2-Step Nilpotent Groups with a Left Invariant Metric. II*,
  Transactions of the American Mathematical Society (1994),
  DOI `10.1090/s0002-9947-1994-1250818-2`.
- Roger Howe, *On the role of the Heisenberg group in harmonic analysis*, Bulletin of the American
  Mathematical Society (1980), DOI `10.1090/s0273-0979-1980-14825-9`.
-/

public section

namespace PaperLib

open scoped commutatorElement PaperLib.Group.IsTwoStepNilpotent

namespace Group.IsTwoStepNilpotent

/-! ### 1. Left Commutator Homomorphisms, Centralizer Quotients, and Conjugacy Cosets -/

section LeftCommutatorHom

/-- For $x \in G$ in a two-step nilpotent group $G$, `commutatorHomLeft G x` is the group
homomorphism $\gamma_x : G \to [G, G]$ sending $y \mapsto [x, y]$. -/
def commutatorHomLeft (G : Type*) [Group G] [Group.IsTwoStepNilpotent G] (x : G) :
    G →* commutator G where
  toFun y := commutatorSubgroupElement x y
  map_one' := commutatorSubgroupElement_one_right x
  map_mul' y₁ y₂ := commutatorSubgroupElement_mul_right x y₁ y₂

/-- Explicit function-level formula for
`PaperLib.Group.IsTwoStepNilpotent.commutatorHomLeft`. -/
theorem commutatorHomLeft_def (G : Type*) [Group G] [Group.IsTwoStepNilpotent G] (x : G) :
    (commutatorHomLeft G x : G → commutator G) = fun y ↦ commutatorSubgroupElement x y := by rfl

/-- Applying `commutatorHomLeft G x` to $y$ evaluates `commutatorSubgroupElement x y`. -/
@[simp, grind =]
theorem commutatorHomLeft_apply {G : Type*} [Group G] [Group.IsTwoStepNilpotent G] (x y : G) :
    commutatorHomLeft G x y = commutatorSubgroupElement x y := by rfl

end LeftCommutatorHom

section CentralizerAndConjugacy

variable {G : Type*} [Group G] [Group.IsTwoStepNilpotent G]

/-- For $x \in G$ in a two-step nilpotent group, the kernel of $\gamma_x : y \mapsto [x, y]$ is the
centralizer $C_G(x) = \mathrm{centralizer}\,\{x\}$. -/
theorem ker_commutatorHomLeft (x : G) :
    (commutatorHomLeft G x).ker = Subgroup.centralizer ({x} : Set G) := by
  ext y
  rw [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.mem_centralizer_iff]
  simp only [commutatorHomLeft_apply, coe_commutatorSubgroupElement, Subgroup.coe_one,
    Set.mem_singleton_iff, forall_eq, commutatorElement_eq_one_iff_mul_comm]

/-- In a two-step nilpotent group, the centralizer of any singleton $\{x\}$ is a normal subgroup,
being the kernel of `commutatorHomLeft G x`. -/
scoped instance normal_centralizer_singleton (x : G) :
    (Subgroup.centralizer ({x} : Set G)).Normal := by
  rw [← ker_commutatorHomLeft x]; infer_instance

/-- The canonical group homomorphism $G / C_G(x) \to [G, G]$ induced by $y \mapsto [x, y]$. -/
def quotientCentralizerHom (x : G) : G ⧸ Subgroup.centralizer ({x} : Set G) →* commutator G :=
  QuotientGroup.lift (Subgroup.centralizer ({x} : Set G)) (commutatorHomLeft G x)
    (ker_commutatorHomLeft x).symm.le

/-- Explicit definition of `PaperLib.Group.IsTwoStepNilpotent.quotientCentralizerHom`. -/
theorem quotientCentralizerHom_def (x : G) :
    quotientCentralizerHom x =
      QuotientGroup.lift (Subgroup.centralizer ({x} : Set G)) (commutatorHomLeft G x)
        (ker_commutatorHomLeft x).symm.le := by rfl

/-- Evaluating `quotientCentralizerHom x` on a centralizer coset representative $y$ yields
`commutatorSubgroupElement x y`. -/
@[simp, grind =]
theorem quotientCentralizerHom_mk (x y : G) :
    quotientCentralizerHom x (y : G ⧸ Subgroup.centralizer ({x} : Set G)) =
      commutatorSubgroupElement x y := by rfl

/-- `quotientCentralizerHom x` embeds $G / C_G(x)$ injectively into $[G, G]$. -/
theorem quotientCentralizerHom_injective (x : G) :
    Function.Injective (quotientCentralizerHom (G := G) x) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  induction q using QuotientGroup.induction_on with
  | H y =>
    rw [MonoidHom.mem_ker, quotientCentralizerHom_mk] at hq
    have hy : y ∈ (commutatorHomLeft G x).ker := by
      rw [MonoidHom.mem_ker, commutatorHomLeft_apply]
      exact hq
    rw [ker_commutatorHomLeft] at hy
    rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
    exact hy

/-- In a two-step nilpotent group, the conjugacy class $\mathrm{Cl}_G(x)$ equals the right coset
$\{c x \mid c \in \mathrm{im}(\gamma_x)\}$ of the subgroup $\mathrm{im}(\gamma_x) \le [G, G]$. -/
theorem conjugatesOf_eq_range_commutatorHomLeft_mul (x : G) :
    conjugatesOf x =
      (fun c : commutator G ↦ (c : G) * x) ''
        ((commutatorHomLeft G x).range : Set (commutator G)) := by
  ext z
  simp only [conjugatesOf, Set.mem_ofPred_eq, isConj_iff, Set.mem_image, SetLike.mem_coe,
    MonoidHom.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    refine ⟨commutatorHomLeft G x y⁻¹, ⟨y⁻¹, rfl⟩, ?_⟩
    simp only [commutatorHomLeft_apply, coe_commutatorSubgroupElement,
      commutatorElement_inv_right, commutatorElement_inv, conj_eq_commutatorElement_mul]
  · rintro ⟨c, ⟨y, rfl⟩, rfl⟩
    refine ⟨y⁻¹, ?_⟩
    simp only [commutatorHomLeft_apply, coe_commutatorSubgroupElement,
      conj_eq_commutatorElement_mul, commutatorElement_inv_left, commutatorElement_inv]

private lemma mul_inv_mem_commutator_of_mem_conjugatesOf {x z : G} (hz : z ∈ conjugatesOf x) :
    z * x⁻¹ ∈ commutator G := by
  rw [conjugatesOf_eq_range_commutatorHomLeft_mul] at hz
  rcases hz with ⟨c, -, rfl⟩
  simp

private lemma mul_inv_mem_range_commutatorHomLeft_of_mem_conjugatesOf {x z : G}
    (hz : z ∈ conjugatesOf x) :
    (⟨z * x⁻¹, mul_inv_mem_commutator_of_mem_conjugatesOf hz⟩ : commutator G) ∈
      (commutatorHomLeft G x).range := by
  have hz' := hz
  rw [conjugatesOf_eq_range_commutatorHomLeft_mul] at hz'
  rcases hz' with ⟨c, hc, hcx⟩
  have hval : z * x⁻¹ = (c : G) := by rw [← hcx, mul_inv_cancel_right]
  have hzc : (⟨z * x⁻¹, mul_inv_mem_commutator_of_mem_conjugatesOf hz⟩ : commutator G) = c :=
    Subtype.ext hval
  rwa [hzc]

/-- Constructive bijection between the conjugacy class `conjugatesOf x` and the commutator image
subgroup `(commutatorHomLeft G x).range`, sending $z \mapsto z x^{-1}$ with inverse
$c \mapsto c x$. -/
def conjugatesOfEquivRange (x : G) : ↥(conjugatesOf x) ≃ ↥(commutatorHomLeft G x).range where
  toFun z := ⟨⟨z.1 * x⁻¹, mul_inv_mem_commutator_of_mem_conjugatesOf z.2⟩,
    mul_inv_mem_range_commutatorHomLeft_of_mem_conjugatesOf z.2⟩
  invFun c := ⟨((c.1 : commutator G) : G) * x, by
    rw [conjugatesOf_eq_range_commutatorHomLeft_mul]; exact ⟨c.1, c.2, rfl⟩⟩
  left_inv z := Subtype.ext (inv_mul_cancel_right z.1 x)
  right_inv c := Subtype.ext (Subtype.ext (mul_inv_cancel_right (c.1 : G) x))

/-- Coercing `conjugatesOfEquivRange x z` to $G$ yields $z x^{-1}$. -/
@[simp, grind =]
theorem coe_conjugatesOfEquivRange_apply (x : G) (z : ↥(conjugatesOf x)) :
    (((conjugatesOfEquivRange x z : ↥(commutatorHomLeft G x).range) : commutator G) : G) =
      (z : G) * x⁻¹ := by rfl

/-- Coercing `(conjugatesOfEquivRange x).symm c` to $G$ yields $c x$. -/
@[simp, grind =]
theorem coe_conjugatesOfEquivRange_symm_apply (x : G) (c : ↥(commutatorHomLeft G x).range) :
    ((conjugatesOfEquivRange x).symm c : G) = ((c : commutator G) : G) * x := by rfl

/-- The natural cardinality of the conjugacy class `conjugatesOf x` equals `[G : C_G(x)]`. -/
theorem card_conjugatesOf_eq_index_centralizer (x : G) :
    Nat.card ↥(conjugatesOf x) = (Subgroup.centralizer ({x} : Set G)).index := by
  rw [← ker_commutatorHomLeft x, Subgroup.index_ker, Nat.card_congr (conjugatesOfEquivRange x)]

/-- Whenever $[G, G]$ is finite in a two-step nilpotent group, every conjugacy class
`conjugatesOf x` is finite. -/
theorem finite_conjugatesOf_of_finite_commutator [Finite ↥(commutator G)] (x : G) :
    Finite ↥(conjugatesOf x) :=
  Finite.of_equiv _ (conjugatesOfEquivRange x).symm

/-- The natural cardinality of `conjugatesOf x` divides `Nat.card ↥(commutator G)`. -/
theorem card_conjugatesOf_dvd_card_commutator (x : G) :
    Nat.card ↥(conjugatesOf x) ∣ Nat.card ↥(commutator G) := by
  rw [Nat.card_congr (conjugatesOfEquivRange x)]
  exact Subgroup.card_subgroup_dvd_card (commutatorHomLeft G x).range

/-- Guarded finite-commutator divisibility: when $[G, G]$ is finite, `Nat.card ↥(conjugatesOf x)`
is strictly positive (ruling out the infinite-type `Nat.card = 0` convention) and divides
`Nat.card ↥(commutator G)`. -/
theorem card_conjugatesOf_pos_and_dvd_card_commutator [Finite ↥(commutator G)] (x : G) :
    0 < Nat.card ↥(conjugatesOf x) ∧ Nat.card ↥(conjugatesOf x) ∣ Nat.card ↥(commutator G) := by
  have : Finite ↥(conjugatesOf x) := finite_conjugatesOf_of_finite_commutator x
  have : Nonempty ↥(conjugatesOf x) := ⟨⟨x, mem_conjugatesOf_self⟩⟩
  exact ⟨Nat.card_pos, card_conjugatesOf_dvd_card_commutator x⟩

end CentralizerAndConjugacy

/-- Nontrivial abelian witness on `Multiplicative ℤ`: every left commutator homomorphism
`commutatorHomLeft` is trivial and every singleton centralizer equals `⊤`. -/
theorem commutatorHomLeft_mul_int_eq_one_and_centralizer_eq_top :
    Nontrivial (Multiplicative ℤ) ∧
      ∀ x : Multiplicative ℤ,
        commutatorHomLeft (Multiplicative ℤ) x = 1 ∧
          Subgroup.centralizer ({x} : Set (Multiplicative ℤ)) = ⊤ := by
  refine ⟨inferInstance, fun x ↦ ?_⟩
  have hhom : commutatorHomLeft (Multiplicative ℤ) x = 1 :=
    MonoidHom.ext fun y ↦ Subtype.ext <| by
      simp only [commutatorHomLeft_apply, coe_commutatorSubgroupElement, MonoidHom.one_apply,
        Subgroup.coe_one]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm' x y)
  refine ⟨hhom, ?_⟩
  rw [← ker_commutatorHomLeft x, hhom, MonoidHom.ker_one]

end Group.IsTwoStepNilpotent

namespace HeisenbergGroup

open TauCeti.HeisenbergGroup

/-! ### 2. Symplectic Commutator Pairing on the Heisenberg Group and Nontrivial Witnesses -/

/-- Over any ring $R$, the additive group of the commutator subgroup of
`TauCeti.HeisenbergGroup R` is canonically isomorphic to $(R, +)$ via the $z$-coordinate. -/
def zAxisAddEquiv (R : Type*) [Ring R] :
    Additive ↥(commutator (TauCeti.HeisenbergGroup R)) ≃+ R where
  toFun a := (Additive.toMul a).1.z
  invFun r := Additive.ofMul ⟨⟨0, 0, r⟩, by
    rw [commutator_eq_zAxis, mem_zAxis_iff]
    exact ⟨rfl, rfl⟩⟩
  left_inv a := by
    obtain ⟨⟨g, hg⟩, rfl⟩ := Additive.ofMul.surjective a
    have hgx : g.x = 0 ∧ g.y = 0 := by
      rwa [commutator_eq_zAxis, mem_zAxis_iff] at hg
    apply congrArg Additive.ofMul
    ext : 1
    ext <;> simp [hgx.1, hgx.2]
  right_inv r := by rfl
  map_add' a b := by
    obtain ⟨⟨g₁, hg₁⟩, rfl⟩ := Additive.ofMul.surjective a
    obtain ⟨⟨g₂, hg₂⟩, rfl⟩ := Additive.ofMul.surjective b
    have h₁ : g₁.x = 0 ∧ g₁.y = 0 := by
      rwa [commutator_eq_zAxis, mem_zAxis_iff] at hg₁
    have h₂ : g₂.x = 0 ∧ g₂.y = 0 := by
      rwa [commutator_eq_zAxis, mem_zAxis_iff] at hg₂
    rw [← ofMul_mul, toMul_ofMul, toMul_ofMul, toMul_ofMul]
    change (g₁ * g₂).z = g₁.z + g₂.z
    simp [h₁.1, h₂.2]

/-- Explicit function-level formula for `PaperLib.HeisenbergGroup.zAxisAddEquiv`. -/
theorem zAxisAddEquiv_def (R : Type*) [Ring R]
    (a : Additive ↥(commutator (TauCeti.HeisenbergGroup R))) :
    zAxisAddEquiv R a = (Additive.toMul a).1.z := by rfl

/-- Applying `zAxisAddEquiv R` to `Additive.ofMul a` extracts the $z$-coordinate `a.1.z`. -/
@[simp, grind =]
theorem zAxisAddEquiv_apply {R : Type*} [Ring R]
    (a : commutator (TauCeti.HeisenbergGroup R)) :
    zAxisAddEquiv R (Additive.ofMul a) = a.1.z := by rfl

/-- Applying `(zAxisAddEquiv R).symm` to $r \in R$ embeds $(0, 0, r)$ into
`Additive ↥(commutator (TauCeti.HeisenbergGroup R))`. -/
@[simp, grind =]
theorem zAxisAddEquiv_symm_apply {R : Type*} [Ring R] (r : R) :
    (zAxisAddEquiv R).symm r =
      Additive.ofMul ⟨⟨0, 0, r⟩, by
        rw [commutator_eq_zAxis, mem_zAxis_iff]
        exact ⟨rfl, rfl⟩⟩ := by rfl

/-- Over any ring $R$, under `abelianizationMulEquiv` and `zAxisAddEquiv`, the abelianization
commutator pairing on `TauCeti.HeisenbergGroup R` evaluates to the standard symplectic form
$((x_1, y_1), (x_2, y_2)) \mapsto x_1 y_2 - x_2 y_1$. -/
theorem zAxisAddEquiv_abelianizationCommutatorPairing {R : Type*} [Ring R] (u v : R × R) :
    zAxisAddEquiv R
      (Group.IsTwoStepNilpotent.abelianizationCommutatorPairing (TauCeti.HeisenbergGroup R)
        (Additive.ofMul (abelianizationMulEquiv.symm (Multiplicative.ofAdd u)))
        (Additive.ofMul (abelianizationMulEquiv.symm (Multiplicative.ofAdd v)))) =
      u.1 * v.2 - v.1 * u.2 := by
  simp [commutatorElement_eq]

/-- Over any ring $R$, evaluating `centerCommutatorPairing` on central cosets of $a, b \in H(R)$
via `zAxisAddEquiv` yields $a_x b_y - b_x a_y$. -/
theorem zAxisAddEquiv_centerCommutatorPairing {R : Type*} [Ring R]
    (a b : TauCeti.HeisenbergGroup R) :
    zAxisAddEquiv R
      (Group.IsTwoStepNilpotent.centerCommutatorPairing (TauCeti.HeisenbergGroup R)
        (Additive.ofMul (a : TauCeti.HeisenbergGroup R ⧸
          Subgroup.center (TauCeti.HeisenbergGroup R)))
        (Additive.ofMul (b : TauCeti.HeisenbergGroup R ⧸
          Subgroup.center (TauCeti.HeisenbergGroup R)))) =
      a.x * b.y - b.x * a.y := by
  simp [commutatorElement_eq]

/-- Over any nontrivial ring $R$, `abelianizationCommutatorPairing (TauCeti.HeisenbergGroup R)` is
nonzero. -/
theorem abelianizationCommutatorPairing_ne_zero (R : Type*) [Ring R] [Nontrivial R] :
    Group.IsTwoStepNilpotent.abelianizationCommutatorPairing (TauCeti.HeisenbergGroup R) ≠ 0 := by
  intro h
  have hval := congrArg (zAxisAddEquiv R)
    (DFunLike.congr_fun
      (DFunLike.congr_fun h
        (Additive.ofMul (abelianizationMulEquiv.symm (Multiplicative.ofAdd ((1 : R), (0 : R))))))
      (Additive.ofMul (abelianizationMulEquiv.symm (Multiplicative.ofAdd ((0 : R), (1 : R))))))
  rw [zAxisAddEquiv_abelianizationCommutatorPairing] at hval
  simp only [mul_one, mul_zero, sub_zero, AddMonoidHom.zero_apply, map_zero] at hval
  exact one_ne_zero hval

/-- Nontrivial non-abelian witness on `TauCeti.HeisenbergGroup ℤ`: the commutator pairing is
nonzero and the centralizer of $(1, 0, 0)$ is a proper subgroup of `TauCeti.HeisenbergGroup ℤ`. -/
theorem centralizer_mk_one_zero_zero_ne_top :
    Nontrivial (TauCeti.HeisenbergGroup ℤ) ∧
      Group.IsTwoStepNilpotent.abelianizationCommutatorPairing (TauCeti.HeisenbergGroup ℤ) ≠ 0 ∧
      Subgroup.centralizer ({(⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ)} :
        Set (TauCeti.HeisenbergGroup ℤ)) ≠ ⊤ := by
  refine ⟨⟨⟨1, 0, 0⟩, 1, fun h ↦ one_ne_zero (congrArg TauCeti.HeisenbergGroup.x h)⟩,
    abelianizationCommutatorPairing_ne_zero ℤ, fun htop ↦ ?_⟩
  have hmem : (⟨0, 1, 0⟩ : TauCeti.HeisenbergGroup ℤ) ∈
      Subgroup.centralizer ({(⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ)} :
        Set (TauCeti.HeisenbergGroup ℤ)) := by
    rw [htop]
    exact Subgroup.mem_top _
  rw [Subgroup.mem_centralizer_iff] at hmem
  have hcomm := congrArg TauCeti.HeisenbergGroup.z (hmem ⟨1, 0, 0⟩ rfl)
  simp at hcomm

end HeisenbergGroup

end PaperLib
