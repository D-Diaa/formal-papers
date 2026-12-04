module

public import PaperLib.GroupTheory.ExteriorPower.NonabelianSquare
public import PaperLib.GroupTheory.ExteriorPower.Wedge2
public import PaperLib.GroupTheory.ExteriorPower.Wedge3
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Exterior Multiplication Pairings and Abelianization Comparisons

This module connects the multiplicative exterior powers $\Lambda^2 G$ (`Wedge2 G`) and
$\Lambda^3 G$ (`Wedge3 G`) of commutative groups with graded exterior-algebra multiplication and
compares the Miller–Brown–Loday non-abelian exterior square $G \wedge G$
(`NonabelianExteriorSquare G`) with $\Lambda^2(G^{\mathrm{ab}})$:

1. **Exterior multiplication pairing** (`wedge2Wedge1`): for a commutative group $G$, the pure
   triple assignment $(u, v) \mapsto (w \mapsto u \wedge v \wedge w)$ descends to a canonical
   additive homomorphism $\Lambda^2 G \to+ (\mathrm{Additive}(G) \to+ \Lambda^3 G)$ that is natural
   with respect to group homomorphisms (`Wedge3.map_wedge2Wedge1`) and intertwines under
   `Wedge2.equivExteriorPower` and `Wedge3.equivExteriorPower` with the $\mathbb{Z}$-module graded
   exterior product `exteriorPower.wedge ℤ (Additive G) 2 1`
   (`Wedge3.equivExteriorPower_wedge2Wedge1`).
2. **Abelianization comparison** (`NonabelianExteriorSquare.toWedge2Abelianization`): for an
   arbitrary group $G$, projecting factors to $G^{\mathrm{ab}}$ induces a canonical surjective group
   homomorphism $G \wedge G \twoheadrightarrow \mathrm{Multiplicative}(\Lambda^2 G^{\mathrm{ab}})$
   that is natural with respect to `Abelianization.map`, annihilates every conjugate pair
   $g \wedge (z g z^{-1})$ (`NonabelianExteriorSquare.toWedge2Abelianization_wedge_conj_eq_one`),
   and fails to be injective on $S_3 = \mathrm{Perm}(\mathrm{Fin}\, 3)$
   (`NonabelianExteriorSquare.not_injective_toWedge2Abelianization_permFin3`).
3. **Commutative equivalence** (`NonabelianExteriorSquare.mulEquivWedge2`,
   `NonabelianExteriorSquare.addEquivWedge2`): when $G$ is commutative, $G \wedge G$ is canonically
   isomorphic to $\Lambda^2 G$ both multiplicatively and additively.

## Main declarations

- `wedge2Wedge1`, `wedge2Wedge1_wedge2`, `wedge2Wedge1_wedge2_apply`, `Wedge3.map_wedge2Wedge1`,
  `Wedge3.equivExteriorPower_wedge2Wedge1`: exterior multiplication pairing
  $\Lambda^2 G \to+ (\mathrm{Additive}(G) \to+ \Lambda^3 G)$, functorial naturality, and
  compatibility with `exteriorPower.wedge`.
- `NonabelianExteriorSquare.isCrossedAlternating_wedge2_abelianization`,
  `NonabelianExteriorSquare.toWedge2Abelianization`,
  `NonabelianExteriorSquare.map_toWedge2Abelianization`,
  `NonabelianExteriorSquare.toWedge2Abelianization_surjective`,
  `NonabelianExteriorSquare.toWedge2Abelianization_wedge_conj_eq_one`: canonical surjective
  comparison $G \wedge G \twoheadrightarrow \Lambda^2(G^{\mathrm{ab}})$ and conjugate annihilation.
- `NonabelianExteriorSquare.toWedge2Abelianization_wedge_swap_fin3`,
  `NonabelianExteriorSquare.not_injective_toWedge2Abelianization_permFin3`: explicit nontrivial
  kernel witness on $\mathrm{Perm}(\mathrm{Fin}\, 3)$.
- `NonabelianExteriorSquare.mulEquivWedge2`, `NonabelianExteriorSquare.addEquivWedge2`: canonical
  multiplicative and additive isomorphisms between $G \wedge G$ and $\Lambda^2 G$ for commutative
  groups.
-/

public section

section ExteriorPairing

variable {G H : Type*} [CommGroup G] [CommGroup H]

/-- Exterior multiplication pairing $\Lambda^2 G \to+ (\mathrm{Additive}(G) \to+ \Lambda^3 G)$
sending $u \wedge v$ and $w \in G$ to the pure triple wedge
$u \wedge v \wedge w \in \Lambda^3 G$. -/
@[expose]
def wedge2Wedge1 : Wedge2 G →+ Additive G →+ Wedge3 G :=
  Wedge2.lift
    (fun u v ↦
      { toFun := fun z ↦ wedge3 u v (Additive.toMul z)
        map_zero' := by rw [toMul_zero, wedge3_one_right]
        map_add' := fun z₁ z₂ ↦ by rw [toMul_add, wedge3_mul_right] })
    (isAlternatingMulBilinear_iff.mpr
      ⟨fun u₁ u₂ v ↦ AddMonoidHom.ext fun z ↦ wedge3_mul_left u₁ u₂ v (Additive.toMul z),
        fun u v₁ v₂ ↦ AddMonoidHom.ext fun z ↦ wedge3_mul_mid u v₁ v₂ (Additive.toMul z),
        fun u ↦ AddMonoidHom.ext fun z ↦ wedge3_self_12 u (Additive.toMul z)⟩)

/-- Definitional unfolding equation for `wedge2Wedge1`. -/
lemma wedge2Wedge1_def :
    wedge2Wedge1 (G := G) =
      Wedge2.lift
        (fun u v ↦
          { toFun := fun z ↦ wedge3 u v (Additive.toMul z)
            map_zero' := by rw [toMul_zero, wedge3_one_right]
            map_add' := fun z₁ z₂ ↦ by rw [toMul_add, wedge3_mul_right] })
        (isAlternatingMulBilinear_iff.mpr
          ⟨fun u₁ u₂ v ↦ AddMonoidHom.ext fun z ↦ wedge3_mul_left u₁ u₂ v (Additive.toMul z),
            fun u v₁ v₂ ↦ AddMonoidHom.ext fun z ↦ wedge3_mul_mid u v₁ v₂ (Additive.toMul z),
            fun u ↦ AddMonoidHom.ext fun z ↦ wedge3_self_12 u (Additive.toMul z)⟩) :=
  rfl

/-- Evaluation of `wedge2Wedge1 (wedge2 u v)` at an element $z \in \mathrm{Additive}(G)$. -/
@[grind =]
theorem wedge2Wedge1_wedge2_apply (u v : G) (z : Additive G) :
    wedge2Wedge1 (wedge2 u v) z = wedge3 u v (Additive.toMul z) :=
  DFunLike.congr_fun (Wedge2.lift_wedge2 _ _ u v) z

/-- On a pure wedge $u \wedge v \in \Lambda^2 G$ and $\mathrm{ofMul}(w) \in \mathrm{Additive}(G)$,
`wedge2Wedge1` produces the pure triple wedge $u \wedge v \wedge w \in \Lambda^3 G$. -/
@[simp, grind =]
theorem wedge2Wedge1_wedge2 (u v w : G) :
    wedge2Wedge1 (wedge2 u v) (Additive.ofMul w) = wedge3 u v w :=
  wedge2Wedge1_wedge2_apply u v (Additive.ofMul w)

/-- Functorial naturality of `wedge2Wedge1` with respect to a group homomorphism
$\varphi : G \to* H$. -/
theorem Wedge3.map_wedge2Wedge1 (φ : G →* H) (x : Wedge2 G) (z : Additive G) :
    Wedge3.map φ (wedge2Wedge1 x z) =
      wedge2Wedge1 (Wedge2.map φ x) (MonoidHom.toAdditive φ z) := by
  let evalZ : (Additive G →+ Wedge3 G) →+ Wedge3 G :=
    AddMonoidHom.mk' (fun f ↦ f z) fun _ _ ↦ rfl
  let evalPhiZ : (Additive H →+ Wedge3 H) →+ Wedge3 H :=
    AddMonoidHom.mk' (fun f ↦ f (MonoidHom.toAdditive φ z)) fun _ _ ↦ rfl
  have hhom : (Wedge3.map φ).comp (evalZ.comp wedge2Wedge1) =
      evalPhiZ.comp (wedge2Wedge1.comp (Wedge2.map φ)) :=
    Wedge2.hom_ext fun u v ↦ by
      change Wedge3.map φ (wedge2Wedge1 (wedge2 u v) z) =
        wedge2Wedge1 (Wedge2.map φ (wedge2 u v)) (MonoidHom.toAdditive φ z)
      rw [wedge2Wedge1_wedge2_apply, Wedge3.map_wedge3, Wedge2.map_wedge2,
        wedge2Wedge1_wedge2_apply]
      rfl
  exact DFunLike.congr_fun hhom x

/-- Under `Wedge2.equivExteriorPower` and `Wedge3.equivExteriorPower`, the multiplicative exterior
pairing `wedge2Wedge1` agrees with the graded $\mathbb{Z}$-module wedge product
`exteriorPower.wedge ℤ (Additive G) 2 1`. -/
theorem Wedge3.equivExteriorPower_wedge2Wedge1 (x : Wedge2 G) (z : Additive G) :
    Wedge3.equivExteriorPower G (wedge2Wedge1 x z) =
      exteriorPower.wedge ℤ (Additive G) 2 1 (Wedge2.equivExteriorPower G x)
        ((exteriorPower.oneEquiv ℤ (Additive G)).symm z) := by
  let evalZ : (Additive G →+ Wedge3 G) →+ Wedge3 G :=
    AddMonoidHom.mk' (fun f ↦ f z) fun _ _ ↦ rfl
  let y₁ : ⋀[ℤ]^1 (Additive G) := (exteriorPower.oneEquiv ℤ (Additive G)).symm z
  let rhsHom : Wedge2 G →+ ⋀[ℤ]^3 (Additive G) :=
    ((exteriorPower.wedge ℤ (Additive G) 2 1).flip y₁).toAddMonoidHom.comp
      (Wedge2.equivExteriorPower G).toAddMonoidHom
  have hhom : (Wedge3.equivExteriorPower G).toAddMonoidHom.comp (evalZ.comp wedge2Wedge1) =
      rhsHom :=
    Wedge2.hom_ext fun u v ↦ by
      change Wedge3.equivExteriorPower G (wedge2Wedge1 (wedge2 u v) z) =
        exteriorPower.wedge ℤ (Additive G) 2 1 (Wedge2.equivExteriorPower G (wedge2 u v))
          ((exteriorPower.oneEquiv ℤ (Additive G)).symm z)
      rw [wedge2Wedge1_wedge2_apply, Wedge3.equivExteriorPower_apply_wedge3,
        Wedge2.equivExteriorPower_apply_wedge2, exteriorPower.oneEquiv_symm_apply,
        exteriorPower.wedge_ιMulti]
      refine congrArg (exteriorPower.ιMulti ℤ 3) ?_
      ext i
      fin_cases i <;> rfl
  exact DFunLike.congr_fun hhom x

end ExteriorPairing

namespace NonabelianExteriorSquare

section AbelianizationComparison

variable {G H : Type*} [Group G] [Group H]

private lemma abelianization_of_conj (a b : G) :
    Group.Abelianization.of (a * b * a⁻¹) = Group.Abelianization.of b := by
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]

/-- Projecting $G \times G$ to $\Lambda^2(G^{\mathrm{ab}})$ defines a crossed-alternating map from
any group $G$ into $\mathrm{Multiplicative}(\Lambda^2 G^{\mathrm{ab}})$. -/
theorem isCrossedAlternating_wedge2_abelianization :
    IsCrossedAlternating
      (fun g h : G ↦ Multiplicative.ofAdd (wedge2 (Group.Abelianization.of g)
        (Group.Abelianization.of h))) :=
  isCrossedAlternating_iff.mpr
    ⟨fun g₁ g₂ h ↦ by
      rw [abelianization_of_conj, abelianization_of_conj, map_mul, wedge2_mul_left, add_comm,
        ofAdd_add],
     fun g h₁ h₂ ↦ by
      rw [abelianization_of_conj, abelianization_of_conj, map_mul, wedge2_mul_right, ofAdd_add],
     fun g ↦ by
      rw [wedge2_self, ofAdd_zero]⟩

/-- Canonical comparison homomorphism
$G \wedge G \to_* \mathrm{Multiplicative}(\Lambda^2 G^{\mathrm{ab}})$ sending $g \wedge h$ to
$\bar{g} \wedge \bar{h}$ in $\Lambda^2(G^{\mathrm{ab}})$. -/
@[expose]
def toWedge2Abelianization :
    NonabelianExteriorSquare G →* Multiplicative (Wedge2 (Group.Abelianization G)) :=
  lift (fun g h ↦ Multiplicative.ofAdd (wedge2 (Group.Abelianization.of g)
    (Group.Abelianization.of h)))
    isCrossedAlternating_wedge2_abelianization

/-- Definitional unfolding equation for `toWedge2Abelianization`. -/
lemma toWedge2Abelianization_def :
    toWedge2Abelianization (G := G) =
      lift (fun g h ↦ Multiplicative.ofAdd (wedge2 (Group.Abelianization.of g)
        (Group.Abelianization.of h)))
        isCrossedAlternating_wedge2_abelianization :=
  rfl

/-- `toWedge2Abelianization` maps a generator $g \wedge h \in G \wedge G$ to the exterior product
of the abelianization classes of $g$ and $h$. -/
@[simp, grind =]
theorem toWedge2Abelianization_wedge (g h : G) :
    toWedge2Abelianization (wedge g h) =
      Multiplicative.ofAdd (wedge2 (Group.Abelianization.of g) (Group.Abelianization.of h)) :=
  lift_wedge _ _ g h

/-- Naturality of `toWedge2Abelianization` with respect to a group homomorphism
$\varphi : G \to* H$ and `Abelianization.map φ`. -/
theorem map_toWedge2Abelianization (φ : G →* H) (x : NonabelianExteriorSquare G) :
    toWedge2Abelianization (map φ x) =
      (Wedge2.map (Group.Abelianization.map φ)).toMultiplicative (toWedge2Abelianization x) := by
  have hhom : toWedge2Abelianization.comp (map φ) =
      ((Wedge2.map (Group.Abelianization.map φ)).toMultiplicative).comp toWedge2Abelianization :=
    hom_ext fun g h ↦ by
      change toWedge2Abelianization (map φ (wedge g h)) =
        (Wedge2.map (Group.Abelianization.map φ)).toMultiplicative
          (toWedge2Abelianization (wedge g h))
      rw [map_wedge, toWedge2Abelianization_wedge, toWedge2Abelianization_wedge,
        AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, Wedge2.map_wedge2,
        Group.Abelianization.map_of, Group.Abelianization.map_of]
  exact DFunLike.congr_fun hhom x

/-- The canonical comparison homomorphism
$G \wedge G \to_* \mathrm{Multiplicative}(\Lambda^2 G^{\mathrm{ab}})$ is surjective for every
group $G$. -/
theorem toWedge2Abelianization_surjective :
    Function.Surjective (toWedge2Abelianization (G := G)) := by
  intro y
  have hw : ∀ w : Wedge2 (Group.Abelianization G),
      ∃ x : NonabelianExteriorSquare G,
        toWedge2Abelianization x = Multiplicative.ofAdd w := fun w ↦
    QuotientAddGroup.induction_on w fun z ↦ by
      rw [← Wedge2.mkHom_def]
      refine FreeAbelianGroup.induction_on z ?_ ?_ ?_ ?_
      · exact ⟨1, by rw [map_one, map_zero, ofAdd_zero]⟩
      · rintro ⟨u, v⟩
        obtain ⟨g, rfl⟩ : ∃ g : G, Group.Abelianization.of g = u := QuotientGroup.mk_surjective u
        obtain ⟨h, rfl⟩ : ∃ h : G, Group.Abelianization.of h = v := QuotientGroup.mk_surjective v
        rw [← wedge2_eq_mkHom]
        exact ⟨wedge g h, toWedge2Abelianization_wedge g h⟩
      · rintro ⟨u, v⟩ ⟨x, hx⟩
        exact ⟨x⁻¹, by rw [map_inv, hx, map_neg, ofAdd_neg]⟩
      · rintro z₁ z₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
        exact ⟨x₁ * x₂, by rw [map_mul, hx₁, hx₂, map_add, ofAdd_add]⟩
  simpa only [ofAdd_toAdd] using hw (Multiplicative.toAdd y)

/-- Every exterior generator of the form $g \wedge (z g z^{-1})$ lies in the kernel of
`toWedge2Abelianization` because conjugate elements become equal in $G^{\mathrm{ab}}$. -/
theorem toWedge2Abelianization_wedge_conj_eq_one (g z : G) :
    toWedge2Abelianization (wedge g (z * g * z⁻¹)) = 1 := by
  rw [toWedge2Abelianization_wedge, abelianization_of_conj, wedge2_self, ofAdd_zero]

/-- In $\mathrm{Perm}(\mathrm{Fin}\, 3)$, the nontrivial exterior generator
$(0\ 1) \wedge (1\ 2)$ maps to $1$ under `toWedge2Abelianization`. -/
theorem toWedge2Abelianization_wedge_swap_fin3 :
    toWedge2Abelianization (wedge (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)) = 1 := by
  have hconj :
      Equiv.swap (1 : Fin 3) 2 =
        Equiv.swap 0 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ := by
    decide
  rw [hconj]
  exact toWedge2Abelianization_wedge_conj_eq_one (Equiv.swap 0 1) (Equiv.swap 0 2)

/-- The canonical comparison homomorphism
$G \wedge G \twoheadrightarrow \Lambda^2(G^{\mathrm{ab}})$ is not injective for
$G = \mathrm{Perm}(\mathrm{Fin}\, 3)$. -/
theorem not_injective_toWedge2Abelianization_permFin3 :
    ¬ Function.Injective (toWedge2Abelianization (G := Equiv.Perm (Fin 3))) := by
  intro hinj
  apply wedge_swap_fin3_ne_one
  apply hinj
  rw [toWedge2Abelianization_wedge_swap_fin3, map_one]

end AbelianizationComparison

section CommutativeEquivalence

private lemma isCrossedAlternating_ofAdd_wedge2 {G : Type*} [CommGroup G] :
    IsCrossedAlternating (fun g h : G ↦ Multiplicative.ofAdd (wedge2 g h)) :=
  isCrossedAlternating_iff.mpr
    ⟨fun g₁ g₂ h ↦ by
      rw [mul_inv_cancel_comm, mul_inv_cancel_comm, wedge2_mul_left, add_comm, ofAdd_add],
     fun g h₁ h₂ ↦ by
      rw [mul_inv_cancel_comm, mul_inv_cancel_comm, wedge2_mul_right, ofAdd_add],
     fun g ↦ by
      rw [wedge2_self, ofAdd_zero]⟩

private lemma isAlternatingMulBilinear_ofMul_wedge {G : Type*} [CommGroup G] :
    IsAlternatingMulBilinear (fun g h : G ↦ Additive.ofMul (wedge g h)) :=
  isAlternatingMulBilinear_iff.mpr
    ⟨fun u₁ u₂ v ↦ by rw [wedge_mul_left_of_commGroup, ofMul_mul],
     fun u v₁ v₂ ↦ by rw [wedge_mul_right_of_commGroup, ofMul_mul],
     fun u ↦ by rw [wedge_self, ofMul_one]⟩

/-- Canonical multiplicative group isomorphism
$G \wedge G \simeq_* \mathrm{Multiplicative}(\Lambda^2 G)$ for a commutative group $G$. -/
def mulEquivWedge2 (G : Type*) [CommGroup G] :
    NonabelianExteriorSquare G ≃* Multiplicative (Wedge2 G) :=
  let fwd : NonabelianExteriorSquare G →* Multiplicative (Wedge2 G) :=
    lift (fun g h ↦ Multiplicative.ofAdd (wedge2 g h)) isCrossedAlternating_ofAdd_wedge2
  let invAdd : Wedge2 G →+ Additive (NonabelianExteriorSquare G) :=
    Wedge2.lift (fun g h ↦ Additive.ofMul (wedge g h))
      isAlternatingMulBilinear_ofMul_wedge
  MonoidHom.toMulEquiv fwd invAdd.toMultiplicative
    (hom_ext fun g h ↦ by
      change invAdd.toMultiplicative (fwd (wedge g h)) = wedge g h
      rw [lift_wedge, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, Wedge2.lift_wedge2]
      rfl)
    (MonoidHom.ext fun y ↦ by
      have hadd :
          (AddMonoidHom.mk' (fun x : Additive (NonabelianExteriorSquare G) ↦
              Multiplicative.toAdd (fwd (Additive.toMul x)))
            (fun x₁ x₂ ↦ by rw [toMul_add, map_mul, toAdd_mul])).comp invAdd =
            AddMonoidHom.id (Wedge2 G) :=
        Wedge2.hom_ext fun g h ↦ by
          change Multiplicative.toAdd (fwd (Additive.toMul (invAdd (wedge2 g h)))) = wedge2 g h
          rw [Wedge2.lift_wedge2, toMul_ofMul, lift_wedge, toAdd_ofAdd]
      change fwd (invAdd.toMultiplicative y) = y
      rw [AddMonoidHom.toMultiplicative_apply_apply]
      have hy := DFunLike.congr_fun hadd (Multiplicative.toAdd y)
      change Multiplicative.toAdd (fwd (Additive.toMul (invAdd (Multiplicative.toAdd y)))) =
        Multiplicative.toAdd y at hy
      exact Multiplicative.toAdd.injective hy)

/-- Canonical additive group isomorphism $\mathrm{Additive}(G \wedge G) \simeq+ \Lambda^2 G$ for a
commutative group $G$. -/
def addEquivWedge2 (G : Type*) [CommGroup G] :
    Additive (NonabelianExteriorSquare G) ≃+ Wedge2 G where
  toFun x := Multiplicative.toAdd (mulEquivWedge2 G (Additive.toMul x))
  invFun y := Additive.ofMul ((mulEquivWedge2 G).symm (Multiplicative.ofAdd y))
  left_inv x := by simp
  right_inv y := by simp
  map_add' x₁ x₂ := by rw [toMul_add, map_mul, toAdd_mul]

variable {G : Type*} [CommGroup G]

/-- Forward action of `mulEquivWedge2 G` on an exterior generator $g \wedge h \in G \wedge G$. -/
@[simp, grind =]
theorem mulEquivWedge2_apply_wedge (g h : G) :
    mulEquivWedge2 G (wedge g h) = Multiplicative.ofAdd (wedge2 g h) :=
  lift_wedge (fun u v : G ↦ Multiplicative.ofAdd (wedge2 u v))
    isCrossedAlternating_ofAdd_wedge2 g h

/-- Inverse action of `mulEquivWedge2 G` on a pure wedge $g \wedge h \in \Lambda^2 G$. -/
@[simp, grind =]
theorem mulEquivWedge2_symm_apply_wedge2 (g h : G) :
    (mulEquivWedge2 G).symm (Multiplicative.ofAdd (wedge2 g h)) = wedge g h := by
  change (Wedge2.lift (fun u v : G ↦ Additive.ofMul (wedge u v))
    isAlternatingMulBilinear_ofMul_wedge).toMultiplicative
    (Multiplicative.ofAdd (wedge2 g h)) = wedge g h
  rw [AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, Wedge2.lift_wedge2]
  rfl

/-- Forward action of `addEquivWedge2 G` on an exterior generator $g \wedge h \in G \wedge G$. -/
@[simp, grind =]
theorem addEquivWedge2_apply_wedge (g h : G) :
    addEquivWedge2 G (Additive.ofMul (wedge g h)) = wedge2 g h := by
  change Multiplicative.toAdd (mulEquivWedge2 G (wedge g h)) = wedge2 g h
  rw [mulEquivWedge2_apply_wedge, toAdd_ofAdd]

/-- Inverse action of `addEquivWedge2 G` on a pure wedge $g \wedge h \in \Lambda^2 G$. -/
@[simp, grind =]
theorem addEquivWedge2_symm_apply_wedge2 (g h : G) :
    (addEquivWedge2 G).symm (wedge2 g h) = Additive.ofMul (wedge g h) := by
  change Additive.ofMul ((mulEquivWedge2 G).symm (Multiplicative.ofAdd (wedge2 g h))) =
    Additive.ofMul (wedge g h)
  rw [mulEquivWedge2_symm_apply_wedge2]

end CommutativeEquivalence

end NonabelianExteriorSquare
