module

public import PaperLib.NumberTheory.ExponentialSum.TwoStepNilpotent.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RepresentationTheory.Basic

/-!
# Central Bicharacter Sums, Discrete Stone–von Neumann Theory, and Moyal–Plancherel Formulas

This module develops central character sums on two-step nilpotent groups together with discrete
Weyl–Heisenberg harmonic analysis—Schrödinger representations, character trace formulas, Stone–von
Neumann irreducibility, Moyal–Plancherel trace identities, and the Weyl quantization isomorphism—on
the Heisenberg group $H(R)$ over associative unital rings and finite commutative rings.

In a two-step nilpotent group $G$ equipped with a multiplicative character $\xi : Z(G) \to k^\times$
of its center:
* every $\xi$-central function $f : G \to k$ satisfies the conjugation-twist formula
  $f(a g a^{-1}) = \xi([a, g]) f(g)$;
* the $\xi$-radical $K_\xi = \{g \in G \mid \forall a \in G,\; \xi([a, g]) = 1\}$ is a normal
  subgroup containing $Z(G)$, and when $G$ is finite and $k$ is an integral domain, the character
  sum $\sum_{a \in G} \xi([a, g])$ evaluates to $|G|$ on $K_\xi$ and $0$ outside $K_\xi$, while any
  $\xi$-central function is orthogonal to every linear character $\chi : G \to k^\times$ whenever
  $\xi$ is nontrivial on $[G, G]$.

On the Heisenberg group $H(R)$ associated to an additive character $\psi : R \to k$:
* the discrete Schrödinger representation $\pi_\psi$ acts on $(R \to k)$ by
  $(\pi_\psi(g)\varphi)(t) = \psi(g_z + t g_y)\varphi(t + g_x)$, sending central elements
  $(0, 0, z)$ to $\psi(z)\,\mathrm{id}$, and integrates on finite rings to the $k$-linear Weyl
  quantization map $W_\psi(F) = \sum_{(x, y) \in R \times R} F(x, y)\,\pi_\psi(x, y, 0)$;
* when $R$ is a finite commutative ring, $k$ is an integral domain, and $\psi$ is primitive,
  $\mathrm{Tr}_k(\pi_\psi(g))$ equals $|R|\,\psi(g_z)$ on $Z(H(R))$ and $0$ outside $Z(H(R))$,
  $\sum_{g \in H(R)} \mathrm{Tr}_k(\pi_\psi(g))\,\mathrm{Tr}_k(\pi_\psi(g^{-1})) = |H(R)|$, the
  cast $|R| \cdot 1_k$ is automatically nonzero in $k$, every $H(R)$-intertwining endomorphism of
  $(R \to k)$ is uniquely scalar, and over a field $K$ the representation $(R \to K)$ is simple;
* compositions of Weyl operators obey the Moyal–Plancherel trace formula
  $\mathrm{Tr}_k(W_\psi(F_1) \circ W_\psi(F_2)) =
  |R| \sum_{(x, y)} F_1(x, y) F_2(-x, -y)\psi(-x y)$,
  making $W_\psi$ injective over any integral domain and a $K$-linear equivalence
  $(R \times R \to K) \simeq_K \mathrm{End}_K(R \to K)$ over any field $K$.

## Main declarations

* `PaperLib.Group.IsTwoStepNilpotent.IsCentralEigenfunction`,
  `PaperLib.Group.IsTwoStepNilpotent.IsCentralEigenfunction.apply_conj`: $\xi$-central functions
  on a group and their commutator conjugation-twist formula in two-step nilpotent groups.
* `PaperLib.Group.IsTwoStepNilpotent.commutatorCharHom`,
  `PaperLib.Group.IsTwoStepNilpotent.commutatorCharKernel`,
  `PaperLib.Group.IsTwoStepNilpotent.center_le_commutatorCharKernel`,
  `PaperLib.Group.IsTwoStepNilpotent.normal_commutatorCharKernel`: left commutator character
  $a \mapsto \xi([a, g])$ and normal $\xi$-radical subgroup $K_\xi \ge Z(G)$.
* `PaperLib.Group.IsTwoStepNilpotent.sum_commutatorChar_eq_card_of_mem`,
  `PaperLib.Group.IsTwoStepNilpotent.sum_commutatorChar_eq_zero_of_not_mem`,
  `PaperLib.Group.IsTwoStepNilpotent.sum_commutatorChar_ite`,
  `PaperLib.Group.IsTwoStepNilpotent.sum_mul_char_eq_zero_of_nontrivial_on_commutator`: commutator
  character sum dichotomy and linear-character orthogonality for $\xi$-central functions.
* `PaperLib.HeisenbergGroup.schrodingerRep`, `PaperLib.HeisenbergGroup.weylOperator`: discrete
  Schrödinger representation $\pi_\psi$ and Weyl quantization map $W_\psi$.
* `PaperLib.HeisenbergGroup.trace_schrodingerRep_of_ne_zero_x`,
  `PaperLib.HeisenbergGroup.trace_schrodingerRep_of_mem_center`,
  `PaperLib.HeisenbergGroup.trace_schrodingerRep_of_not_mem_center`,
  `PaperLib.HeisenbergGroup.trace_schrodingerRep_ite`,
  `PaperLib.HeisenbergGroup.sum_trace_schrodingerRep_mul_inv`,
  `PaperLib.HeisenbergGroup.card_cast_ne_zero_of_isPrimitive`: character trace formula,
  inner-product norm identity, and non-vanishing of $|R|$ in $k$ for primitive $\psi$.
* `PaperLib.HeisenbergGroup.eq_smul_id_of_intertwining_schrodingerRep`,
  `PaperLib.HeisenbergGroup.exists_smul_id_of_intertwining_schrodingerRep`,
  `PaperLib.HeisenbergGroup.eq_bot_or_eq_top_of_schrodingerRep_invariant`,
  `PaperLib.HeisenbergGroup.isSimpleModule_asModule_schrodingerRep`: Schur scalar commutant theorem
  and discrete Stone–von Neumann irreducibility.
* `PaperLib.HeisenbergGroup.trace_weylOperator_comp`,
  `PaperLib.HeisenbergGroup.weylOperator_injective`,
  `PaperLib.HeisenbergGroup.weylOperator_bijective`, `PaperLib.HeisenbergGroup.weylLinearEquiv`:
  Moyal–Plancherel trace formula and Weyl quantization linear equivalence.

## References

- Gerald B. Folland, *Harmonic Analysis in Phase Space*, Princeton University Press, 1989,
  DOI `10.1515/9781400882427`.
- Audrey Terras, *Fourier Analysis on Finite Groups and Applications*, Cambridge University Press,
  1999, DOI `10.1017/cbo9780511626265`.
- Julian Schwinger, *Unitary operator bases*, Proceedings of the National Academy of Sciences
  (1960), DOI `10.1073/pnas.46.4.570`.
- Paul Gérardin, *Weil representations associated to finite fields*, Journal of Algebra (1977),
  DOI `10.1016/0021-8693(77)90394-5`.
- Shamgar Gurevich and Ronny Hadani, *The geometric Weil representation*, Selecta Mathematica
  (2007), DOI `10.1007/s00029-007-0047-3`.
-/

public section

namespace PaperLib

open scoped commutatorElement

namespace Group.IsTwoStepNilpotent

/-! ### Central eigenfunctions, commutator character radical, and character orthogonality -/

section CentralEigenfunction

/-- Given a group $G$ and a multiplicative character $\xi : Z(G) \to k^\times$ of its center, a
function $f : G \to k$ is **$\xi$-central** (`IsCentralEigenfunction ξ f`) if
$f(g z) = \xi(z) f(g)$ for all $g \in G$ and $z \in Z(G)$. -/
def IsCentralEigenfunction {G k : Type*} [Group G] [CommSemiring k]
    (ξ : Subgroup.center G →* kˣ) (f : G → k) : Prop :=
  ∀ (g : G) (z : Subgroup.center G), f (g * z) = (ξ z : k) * f g

/-- Unfolding equivalence for `PaperLib.Group.IsTwoStepNilpotent.IsCentralEigenfunction`. -/
theorem isCentralEigenfunction_iff {G k : Type*} [Group G] [CommSemiring k]
    {ξ : Subgroup.center G →* kˣ} {f : G → k} :
    IsCentralEigenfunction ξ f ↔
      ∀ (g : G) (z : Subgroup.center G), f (g * z) = (ξ z : k) * f g :=
  Iff.rfl

/-- In a two-step nilpotent group $G$, conjugating the argument of a $\xi$-central function
$f : G \to k$ by $a \in G$ twists $f(g)$ by the central commutator character value
$\xi([a, g])$. -/
theorem IsCentralEigenfunction.apply_conj {G k : Type*} [Group G] [IsTwoStepNilpotent G]
    [CommSemiring k] {ξ : Subgroup.center G →* kˣ} {f : G → k}
    (hf : IsCentralEigenfunction ξ f) (a g : G) :
    f (a * g * a⁻¹) = (ξ ⟨⁅a, g⁆, commutatorElement_mem_center a g⟩ : k) * f g := by
  rw [conj_eq_mul_commutatorElement]
  exact isCentralEigenfunction_iff.mp hf g ⟨⁅a, g⁆, commutatorElement_mem_center a g⟩

end CentralEigenfunction

section CommutatorCharKernel

variable {G k : Type*} [Group G] [IsTwoStepNilpotent G] [CommMonoid k]

/-- For a central character $\xi : Z(G) \to k^\times$ on a two-step nilpotent group $G$ and a fixed
element $g \in G$, the map $a \mapsto \xi([a, g])$ is a group homomorphism $G \to k^\times$. -/
def commutatorCharHom (ξ : Subgroup.center G →* kˣ) (g : G) : G →* kˣ where
  toFun a := ξ ⟨⁅a, g⁆, commutatorElement_mem_center a g⟩
  map_one' := by
    have h1 : (⟨⁅(1 : G), g⁆, commutatorElement_mem_center 1 g⟩ : Subgroup.center G) = 1 :=
      Subtype.ext (commutatorElement_one_left g)
    rw [h1, map_one]
  map_mul' a₁ a₂ := by
    have hmul :
        (⟨⁅a₁ * a₂, g⁆, commutatorElement_mem_center (a₁ * a₂) g⟩ : Subgroup.center G) =
          ⟨⁅a₁, g⁆, commutatorElement_mem_center a₁ g⟩ *
            ⟨⁅a₂, g⁆, commutatorElement_mem_center a₂ g⟩ :=
      Subtype.ext (commutatorElement_mul_left a₁ a₂ g)
    rw [hmul, map_mul]

/-- Explicit function-level formula for
`PaperLib.Group.IsTwoStepNilpotent.commutatorCharHom`. -/
theorem commutatorCharHom_def (ξ : Subgroup.center G →* kˣ) (g : G) :
    (commutatorCharHom ξ g : G → kˣ) =
      fun a ↦ ξ ⟨⁅a, g⁆, commutatorElement_mem_center a g⟩ := by
  rfl

/-- Applying `PaperLib.Group.IsTwoStepNilpotent.commutatorCharHom` evaluates $\xi([a, g])$. -/
@[simp, grind =]
theorem commutatorCharHom_apply (ξ : Subgroup.center G →* kˣ) (g a : G) :
    commutatorCharHom ξ g a = ξ ⟨⁅a, g⁆, commutatorElement_mem_center a g⟩ := by
  rfl

/-- The **$\xi$-radical** $K_\xi = \{g \in G \mid \forall a \in G,\; \xi([a, g]) = 1\}$ of a
central character $\xi : Z(G) \to k^\times$ on a two-step nilpotent group $G$. -/
def commutatorCharKernel (ξ : Subgroup.center G →* kˣ) : Subgroup G where
  carrier := {g : G | ∀ a : G, ξ ⟨⁅a, g⁆, commutatorElement_mem_center a g⟩ = 1}
  one_mem' a := by
    have h1 : (⟨⁅a, (1 : G)⁆, commutatorElement_mem_center a 1⟩ : Subgroup.center G) = 1 :=
      Subtype.ext (commutatorElement_one_right a)
    rw [h1, map_one]
  mul_mem' {g₁ g₂} hg₁ hg₂ a := by
    have hmul :
        (⟨⁅a, g₁ * g₂⁆, commutatorElement_mem_center a (g₁ * g₂)⟩ : Subgroup.center G) =
          ⟨⁅a, g₁⁆, commutatorElement_mem_center a g₁⟩ *
            ⟨⁅a, g₂⁆, commutatorElement_mem_center a g₂⟩ :=
      Subtype.ext (commutatorElement_mul_right a g₁ g₂)
    rw [hmul, map_mul, hg₁ a, hg₂ a, mul_one]
  inv_mem' {g} hg a := by
    have hinv :
        (⟨⁅a, g⁻¹⁆, commutatorElement_mem_center a g⁻¹⟩ : Subgroup.center G) =
          (⟨⁅a, g⁆, commutatorElement_mem_center a g⟩ : Subgroup.center G)⁻¹ :=
      Subtype.ext (commutatorElement_inv_right a g)
    rw [hinv, map_inv, hg a, inv_one]

/-- Membership in `PaperLib.Group.IsTwoStepNilpotent.commutatorCharKernel` means $\xi([a, g]) = 1$
for every $a \in G$. -/
theorem mem_commutatorCharKernel_iff {ξ : Subgroup.center G →* kˣ} {g : G} :
    g ∈ commutatorCharKernel ξ ↔
      ∀ a : G, ξ ⟨⁅a, g⁆, commutatorElement_mem_center a g⟩ = 1 :=
  Iff.rfl

/-- An element $g \in G$ lies in `commutatorCharKernel ξ` if and only if the homomorphism
`commutatorCharHom ξ g` is trivial. -/
theorem mem_commutatorCharKernel_iff_commutatorCharHom_eq_one
    {ξ : Subgroup.center G →* kˣ} {g : G} :
    g ∈ commutatorCharKernel ξ ↔ commutatorCharHom ξ g = 1 := by
  rw [DFunLike.ext_iff, mem_commutatorCharKernel_iff]
  rfl

/-- The center $Z(G)$ is contained in the $\xi$-radical `commutatorCharKernel ξ`. -/
theorem center_le_commutatorCharKernel (ξ : Subgroup.center G →* kˣ) :
    Subgroup.center G ≤ commutatorCharKernel ξ := by
  intro z hz
  rw [mem_commutatorCharKernel_iff]
  intro a
  have h1 : (⟨⁅a, z⁆, commutatorElement_mem_center a z⟩ : Subgroup.center G) = 1 :=
    Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz a))
  rw [h1, map_one]

/-- In a two-step nilpotent group $G$, the $\xi$-radical `commutatorCharKernel ξ` is a normal
subgroup. -/
instance normal_commutatorCharKernel (ξ : Subgroup.center G →* kˣ) :
    (commutatorCharKernel ξ).Normal where
  conj_mem g hg x := by
    rw [conj_eq_mul_commutatorElement]
    exact (commutatorCharKernel ξ).mul_mem hg
      (center_le_commutatorCharKernel ξ (commutatorElement_mem_center x g))

end CommutatorCharKernel

section CharacterSums

/-- On a finite two-step nilpotent group $G$, for $g$ in the $\xi$-radical `commutatorCharKernel ξ`,
the character sum $\sum_{a \in G} \xi([a, g])$ equals $|G| \cdot 1_k$. -/
theorem sum_commutatorChar_eq_card_of_mem {G k : Type*} [Group G] [IsTwoStepNilpotent G]
    [Fintype G] [CommSemiring k] {ξ : Subgroup.center G →* kˣ} {g : G}
    (hg : g ∈ commutatorCharKernel ξ) :
    ∑ a : G, (ξ ⟨⁅a, g⁆, commutatorElement_mem_center a g⟩ : k) = Fintype.card G := by
  have h1 : ∀ a : G, (ξ ⟨⁅a, g⁆, commutatorElement_mem_center a g⟩ : k) = 1 := fun a ↦ by
    rw [mem_commutatorCharKernel_iff.mp hg a, Units.val_one]
  simp [h1]

/-- On a finite two-step nilpotent group $G$ over an integral domain $k$, for $g$ outside the
$\xi$-radical `commutatorCharKernel ξ`, the character sum $\sum_{a \in G} \xi([a, g])$ vanishes. -/
theorem sum_commutatorChar_eq_zero_of_not_mem {G k : Type*} [Group G] [IsTwoStepNilpotent G]
    [Fintype G] [CommRing k] [IsDomain k] {ξ : Subgroup.center G →* kˣ} {g : G}
    (hg : g ∉ commutatorCharKernel ξ) :
    ∑ a : G, (ξ ⟨⁅a, g⁆, commutatorElement_mem_center a g⟩ : k) = 0 := by
  rw [mem_commutatorCharKernel_iff] at hg
  push Not at hg
  obtain ⟨b, hb⟩ := hg
  set S : k := ∑ a : G, (commutatorCharHom ξ g a : k)
  have hS : S = (commutatorCharHom ξ g b : k) * S := by
    calc
      S = ∑ a : G, (commutatorCharHom ξ g (a * b) : k) :=
        (Equiv.sum_comp (Equiv.mulRight b) (fun a ↦ (commutatorCharHom ξ g a : k))).symm
      _ = ∑ a : G, (commutatorCharHom ξ g b : k) * (commutatorCharHom ξ g a : k) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_mul, Units.val_mul, mul_comm]
      _ = (commutatorCharHom ξ g b : k) * S := (Finset.mul_sum _ _ _).symm
  have hzero : ((commutatorCharHom ξ g b : k) - 1) * S = 0 := by
    rw [sub_mul, one_mul, ← hS, sub_self]
  have hne : (commutatorCharHom ξ g b : k) - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hb (Units.val_eq_one.mp (by simpa [commutatorCharHom_apply] using h))
  simpa [S, commutatorCharHom_apply] using (mul_eq_zero.mp hzero).resolve_left hne

/-- Combined dichotomy for the commutator character sum $\sum_{a \in G} \xi([a, g])$ on a finite
two-step nilpotent group $G$ with values in an integral domain $k$. -/
theorem sum_commutatorChar_ite {G k : Type*} [Group G] [IsTwoStepNilpotent G] [Fintype G]
    [CommRing k] [IsDomain k] (ξ : Subgroup.center G →* kˣ) (g : G)
    [Decidable (g ∈ commutatorCharKernel ξ)] :
    ∑ a : G, (ξ ⟨⁅a, g⁆, commutatorElement_mem_center a g⟩ : k) =
      if g ∈ commutatorCharKernel ξ then (Fintype.card G : k) else 0 := by
  split_ifs with hg
  · exact sum_commutatorChar_eq_card_of_mem hg
  · exact sum_commutatorChar_eq_zero_of_not_mem hg

/-- **Linear-character orthogonality for nontrivial central twists**: on a finite two-step nilpotent
group $G$ over an integral domain $k$, if $\xi : Z(G) \to k^\times$ is nontrivial on $[G, G]$, then
every $\xi$-central function $f : G \to k$ is orthogonal to every multiplicative character
$\chi : G \to k^\times$. -/
theorem sum_mul_char_eq_zero_of_nontrivial_on_commutator {G k : Type*} [Group G]
    [IsTwoStepNilpotent G] [Fintype G] [CommRing k] [IsDomain k]
    {ξ : Subgroup.center G →* kˣ} {f : G → k} (hf : IsCentralEigenfunction ξ f)
    (hξ : ∃ (c : G) (hc : c ∈ commutator G),
      ξ ⟨c, IsTwoStepNilpotent.commutator_le_center hc⟩ ≠ 1)
    (χ : G →* kˣ) :
    ∑ g : G, f g * (χ g : k) = 0 := by
  obtain ⟨c, hc, hξc⟩ := hξ
  have hker : commutator G ≤ χ.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  have hχc : χ c = 1 := hker hc
  let zc : Subgroup.center G := ⟨c, IsTwoStepNilpotent.commutator_le_center hc⟩
  set I : k := ∑ g : G, f g * (χ g : k)
  have hI : I = (ξ zc : k) * I := by
    calc
      I = ∑ g : G, f (g * c) * (χ (g * c) : k) :=
        (Equiv.sum_comp (Equiv.mulRight c) (fun g ↦ f g * (χ g : k))).symm
      _ = ∑ g : G, (ξ zc : k) * (f g * (χ g : k)) := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have hfg : f (g * c) = (ξ zc : k) * f g := isCentralEigenfunction_iff.mp hf g zc
        rw [hfg, map_mul, hχc, Units.val_mul, Units.val_one, mul_one, mul_assoc]
      _ = (ξ zc : k) * I := (Finset.mul_sum _ _ _).symm
  have hzero : ((ξ zc : k) - 1) * I = 0 := by
    rw [sub_mul, one_mul, ← hI, sub_self]
  have hne : (ξ zc : k) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hξc (Units.val_eq_one.mp h)
  exact (mul_eq_zero.mp hzero).resolve_left hne

end CharacterSums

end Group.IsTwoStepNilpotent

namespace HeisenbergGroup

open TauCeti (HeisenbergGroup)
open TauCeti.HeisenbergGroup

/-! ### Discrete Schrödinger representation and Weyl quantization -/

section SchrodingerWeyl

/-- The **discrete Schrödinger representation** $\pi_\psi$ of the Heisenberg group $H(R)$ on
$(R \to k)$ associated to an additive character $\psi : R \to k$, given by
$(\pi_\psi(g)\varphi)(t) = \psi(g_z + t g_y)\,\varphi(t + g_x)$. -/
def schrodingerRep {R k : Type*} [Ring R] [CommSemiring k] (ψ : AddChar R k) :
    Representation k (HeisenbergGroup R) (R → k) where
  toFun g :=
    { toFun := fun φ t ↦ ψ (g.z + t * g.y) * φ (t + g.x)
      map_add' := fun φ₁ φ₂ ↦ by
        ext t
        exact mul_add _ _ _
      map_smul' := fun c φ ↦ by
        ext t
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact mul_left_comm _ _ _ }
  map_one' := by
    ext φ t
    simp
  map_mul' g h := by
    ext φ t
    simp only [mul_x, mul_y, mul_z, LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp]
    have harg : g.z + h.z + g.x * h.y + t * (g.y + h.y) =
        (g.z + t * g.y) + (h.z + (t + g.x) * h.y) := by
      rw [mul_add, add_mul]
      abel
    rw [harg, AddChar.map_add_eq_mul, mul_assoc, add_assoc]

/-- Explicit function-level formula for `PaperLib.HeisenbergGroup.schrodingerRep`. -/
theorem schrodingerRep_def {R k : Type*} [Ring R] [CommSemiring k] (ψ : AddChar R k)
    (g : HeisenbergGroup R) :
    (schrodingerRep ψ g : (R → k) → (R → k)) =
      fun φ t ↦ ψ (g.z + t * g.y) * φ (t + g.x) := by
  rfl

/-- Pointwise evaluation of the discrete Schrödinger representation
`PaperLib.HeisenbergGroup.schrodingerRep`. -/
@[simp, grind =]
theorem schrodingerRep_apply {R k : Type*} [Ring R] [CommSemiring k] (ψ : AddChar R k)
    (g : HeisenbergGroup R) (φ : R → k) (t : R) :
    schrodingerRep ψ g φ t = ψ (g.z + t * g.y) * φ (t + g.x) := by
  rfl

/-- Central elements $(0, 0, z) \in H(R)$ act under `schrodingerRep ψ` by scalar multiplication by
$\psi(z)$. -/
@[simp]
theorem schrodingerRep_mk_zero_zero {R k : Type*} [Ring R] [CommSemiring k] (ψ : AddChar R k)
    (z : R) :
    schrodingerRep ψ ⟨0, 0, z⟩ = ψ z • LinearMap.id := by
  ext φ t
  simp

/-- The $k$-linear **Weyl quantization map**
$W_\psi : (R \times R \to k) \to \mathrm{End}_k(R \to k)$ on a finite ring $R$, sending a
phase-space symbol $F$ to $\sum_{(x, y) \in R \times R} F(x, y)\,\pi_\psi(x, y, 0)$. -/
def weylOperator {R k : Type*} [Ring R] [Fintype R] [CommSemiring k] (ψ : AddChar R k) :
    (R × R → k) →ₗ[k] ((R → k) →ₗ[k] (R → k)) where
  toFun F := ∑ p : R × R, F p • schrodingerRep ψ ⟨p.1, p.2, 0⟩
  map_add' F₁ F₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c F := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- Explicit function-level formula for `PaperLib.HeisenbergGroup.weylOperator`. -/
theorem weylOperator_def {R k : Type*} [Ring R] [Fintype R] [CommSemiring k] (ψ : AddChar R k) :
    (weylOperator ψ : (R × R → k) → ((R → k) →ₗ[k] (R → k))) =
      fun F ↦ ∑ p : R × R, F p • schrodingerRep ψ ⟨p.1, p.2, 0⟩ := by
  rfl

/-- Operator expansion of `PaperLib.HeisenbergGroup.weylOperator`. -/
@[simp, grind =]
theorem weylOperator_apply {R k : Type*} [Ring R] [Fintype R] [CommSemiring k] (ψ : AddChar R k)
    (F : R × R → k) :
    weylOperator ψ F = ∑ p : R × R, F p • schrodingerRep ψ ⟨p.1, p.2, 0⟩ := by
  rfl

/-- Pointwise action of `weylOperator ψ F` on $\varphi : R \to k$ at $t \in R$. -/
theorem weylOperator_apply_apply {R k : Type*} [Ring R] [Fintype R] [CommSemiring k]
    (ψ : AddChar R k) (F : R × R → k) (φ : R → k) (t : R) :
    weylOperator ψ F φ t = ∑ p : R × R, F p * (ψ (t * p.2) * φ (t + p.1)) := by
  simp [LinearMap.sum_apply, Finset.sum_apply]

end SchrodingerWeyl

/-! ### Character trace formula, non-vanishing cardinality, and Stone–von Neumann irreducibility -/

section TraceAndIrreducibility

private lemma trace_end_pi_eq_sum_single {R k : Type*} [Fintype R] [DecidableEq R] [CommSemiring k]
    (A : (R → k) →ₗ[k] (R → k)) :
    LinearMap.trace k (R → k) A = ∑ s : R, A (Pi.single s 1) s := by
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k R), Matrix.trace]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [Matrix.diag_apply]

private lemma schrodingerRep_mk_zero_single {R k : Type*} [Ring R] [DecidableEq R] [CommSemiring k]
    (ψ : AddChar R k) (y s : R) :
    schrodingerRep ψ ⟨0, y, 0⟩ (Pi.single s 1) = ψ (s * y) • Pi.single s 1 := by
  ext t
  by_cases hts : t = s
  · subst hts
    simp
  · simp [Pi.single_eq_of_ne hts]

private lemma schrodingerRep_mk_right_zero_single {R k : Type*} [Ring R] [DecidableEq R]
    [CommSemiring k] (ψ : AddChar R k) (x s : R) :
    schrodingerRep ψ ⟨x, 0, 0⟩ (Pi.single s 1) = Pi.single (s - x) 1 := by
  ext t
  simp only [schrodingerRep_apply, mul_zero, add_zero, AddChar.map_zero_eq_one, one_mul]
  by_cases hts : t = s - x
  · subst hts
    simp [sub_add_cancel]
  · have hadd : t + x ≠ s := fun h ↦ hts (eq_sub_iff_add_eq.mpr h)
    rw [Pi.single_eq_of_ne hadd, Pi.single_eq_of_ne hts]

private lemma sum_pi_single_smul {R k : Type*} [Fintype R] [DecidableEq R] [Semiring k]
    (φ : R → k) :
    ∑ s : R, φ s • Pi.single s (1 : k) = φ := by
  ext t
  rw [Finset.sum_apply, Finset.sum_eq_single t]
  · simp
  · intro s _ hst
    simp [Pi.single_eq_of_ne hst.symm]
  · intro ht
    exact False.elim (ht (Finset.mem_univ t))

/-- Whenever $g_x \ne 0$ in a finite ring $R$, the discrete Schrödinger operator
`schrodingerRep ψ g` has zero trace on $(R \to k)$. -/
theorem trace_schrodingerRep_of_ne_zero_x {R k : Type*} [Ring R] [Finite R] [CommSemiring k]
    (ψ : AddChar R k) {g : HeisenbergGroup R} (hx : g.x ≠ 0) :
    LinearMap.trace k (R → k) (schrodingerRep ψ g) = 0 := by
  classical
  cases nonempty_fintype R
  rw [trace_end_pi_eq_sum_single]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hne : s + g.x ≠ s := fun h ↦ hx (add_left_cancel (h.trans (add_zero s).symm))
  simp [Pi.single_eq_of_ne hne]

/-- For any central element $g \in Z(H(R))$ over a finite ring $R$, the trace of
`schrodingerRep ψ g` on $(R \to k)$ equals $|R|\,\psi(g_z)$. -/
theorem trace_schrodingerRep_of_mem_center {R k : Type*} [Ring R] [Fintype R] [CommSemiring k]
    (ψ : AddChar R k) {g : HeisenbergGroup R} (hg : g ∈ Subgroup.center (HeisenbergGroup R)) :
    LinearMap.trace k (R → k) (schrodingerRep ψ g) = (Fintype.card R : k) * ψ g.z := by
  classical
  rw [center_eq_zAxis, mem_zAxis_iff] at hg
  rcases hg with ⟨hx, hy⟩
  rw [trace_end_pi_eq_sum_single]
  simp [hx, hy]

/-- When $R$ is a finite commutative ring, $k$ is an integral domain, and $\psi : R \to k$ is a
primitive additive character, the trace of `schrodingerRep ψ g` vanishes for every non-central
element $g \notin Z(H(R))$. -/
theorem trace_schrodingerRep_of_not_mem_center {R k : Type*} [CommRing R] [Finite R]
    [CommRing k] [IsDomain k] {ψ : AddChar R k} (hψ : ψ.IsPrimitive) {g : HeisenbergGroup R}
    (hg : g ∉ Subgroup.center (HeisenbergGroup R)) :
    LinearMap.trace k (R → k) (schrodingerRep ψ g) = 0 := by
  by_cases hx : g.x = 0
  · classical
    cases nonempty_fintype R
    rw [center_eq_zAxis, mem_zAxis_iff, not_and] at hg
    have hy : g.y ≠ 0 := hg hx
    rw [trace_end_pi_eq_sum_single]
    have hsum :
        ∑ s : R, schrodingerRep ψ g (Pi.single s 1) s =
          ψ g.z * ∑ s : R, (ψ.mulShift g.y) s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [hx, AddChar.map_add_eq_mul, AddChar.mulShift_apply, mul_comm s g.y]
    rw [hsum, AddChar.sum_eq_zero_of_ne_one (hψ hy), mul_zero]
  · exact trace_schrodingerRep_of_ne_zero_x ψ hx

/-- Full character trace dichotomy for `schrodingerRep ψ` when $\psi : R \to k$ is primitive over a
finite commutative ring $R$ and an integral domain $k$. -/
theorem trace_schrodingerRep_ite {R k : Type*} [CommRing R] [Fintype R] [CommRing k] [IsDomain k]
    {ψ : AddChar R k} (hψ : ψ.IsPrimitive) (g : HeisenbergGroup R)
    [Decidable (g ∈ Subgroup.center (HeisenbergGroup R))] :
    LinearMap.trace k (R → k) (schrodingerRep ψ g) =
      if g ∈ Subgroup.center (HeisenbergGroup R) then (Fintype.card R : k) * ψ g.z else 0 := by
  split_ifs with hg
  · exact trace_schrodingerRep_of_mem_center ψ hg
  · exact trace_schrodingerRep_of_not_mem_center hψ hg

/-- **Character inner-product norm identity**: for a primitive additive character $\psi : R \to k$
from a finite commutative ring $R$ into an integral domain $k$,
$\sum_{g \in H(R)} \mathrm{Tr}_k(\pi_\psi(g))\,\mathrm{Tr}_k(\pi_\psi(g^{-1})) = |H(R)| \cdot 1_k$.
-/
theorem sum_trace_schrodingerRep_mul_inv {R k : Type*} [CommRing R] [Fintype R] [CommRing k]
    [IsDomain k] {ψ : AddChar R k} (hψ : ψ.IsPrimitive) :
    ∑ g : HeisenbergGroup R,
      LinearMap.trace k (R → k) (schrodingerRep ψ g) *
        LinearMap.trace k (R → k) (schrodingerRep ψ g⁻¹) =
      (Fintype.card (HeisenbergGroup R) : k) := by
  classical
  let f : HeisenbergGroup R → k := fun g ↦
    LinearMap.trace k (R → k) (schrodingerRep ψ g) *
      LinearMap.trace k (R → k) (schrodingerRep ψ g⁻¹)
  change ∑ g : HeisenbergGroup R, f g = (Fintype.card (HeisenbergGroup R) : k)
  rw [← Equiv.sum_comp equivProd.symm f, Fintype.sum_prod_type, Fintype.sum_eq_single 0]
  · rw [Fintype.sum_prod_type, Fintype.sum_eq_single 0]
    · have hterm : ∀ z : R, f (equivProd.symm (0, 0, z)) =
          (Fintype.card R : k) * (Fintype.card R : k) := fun z ↦ by
        have hz : (⟨0, 0, z⟩ : HeisenbergGroup R) ∈ Subgroup.center (HeisenbergGroup R) := by
          rw [center_eq_zAxis, mem_zAxis_iff]
          exact ⟨rfl, rfl⟩
        have hzi : (⟨0, 0, z⟩ : HeisenbergGroup R)⁻¹ ∈ Subgroup.center (HeisenbergGroup R) :=
          (Subgroup.center (HeisenbergGroup R)).inv_mem hz
        dsimp [f]
        rw [equivProd_symm_apply, trace_schrodingerRep_of_mem_center ψ hz,
          trace_schrodingerRep_of_mem_center ψ hzi]
        have hψz : ψ z * ψ ((⟨0, 0, z⟩ : HeisenbergGroup R)⁻¹.z) = 1 := by
          simp [← AddChar.map_add_eq_mul]
        calc
          (Fintype.card R : k) * ψ z *
              ((Fintype.card R : k) * ψ ((⟨0, 0, z⟩ : HeisenbergGroup R)⁻¹.z))
              = (Fintype.card R : k) * (Fintype.card R : k) *
                  (ψ z * ψ ((⟨0, 0, z⟩ : HeisenbergGroup R)⁻¹.z)) := by ring
          _ = (Fintype.card R : k) * (Fintype.card R : k) := by rw [hψz, mul_one]
      have hcard : Fintype.card (HeisenbergGroup R) = Fintype.card R ^ 3 := by
        simpa [Nat.card_eq_fintype_card] using (card_eq (R := R))
      simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      push_cast
      ring
    · intro y hy
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hnot : (⟨0, y, z⟩ : HeisenbergGroup R) ∉ Subgroup.center (HeisenbergGroup R) := by
        rw [center_eq_zAxis, mem_zAxis_iff]
        exact fun h ↦ hy h.2
      dsimp [f]
      rw [equivProd_symm_apply, trace_schrodingerRep_of_not_mem_center hψ hnot, zero_mul]
  · intro x hx
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
    dsimp [f]
    rw [equivProd_symm_apply, trace_schrodingerRep_of_ne_zero_x ψ hx, zero_mul]

/-- If a finite commutative ring $R$ admits a primitive additive character $\psi : R \to k$ into an
integral domain $k$, then $|R| \cdot 1_k \ne 0$ in $k$. -/
theorem card_cast_ne_zero_of_isPrimitive {R k : Type*} [CommRing R] [Fintype R] [CommRing k]
    [IsDomain k] {ψ : AddChar R k} (hψ : ψ.IsPrimitive) :
    (Fintype.card R : k) ≠ 0 := by
  intro hcard
  let p : ℕ := ringChar k
  have hdvd : p ∣ Fintype.card R := (CharP.cast_eq_zero_iff k p (Fintype.card R)).mp hcard
  have hp0 : p ≠ 0 := by
    intro hp0
    rw [hp0, zero_dvd_iff] at hdvd
    exact Fintype.card_ne_zero hdvd
  have hp : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right hp0
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := exists_prime_addOrderOf_dvd_card p hdvd
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, addOrderOf_zero] at hr
    exact hp.ne_one hr.symm
  obtain ⟨y, hy⟩ := AddChar.ne_one_iff.mp (hψ hr_ne)
  rw [AddChar.mulShift_apply] at hy
  have hpr : p • r = 0 := hr ▸ addOrderOf_nsmul_eq_zero r
  have hpow : ψ (r * y) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, ← smul_mul_assoc, hpr, zero_mul, AddChar.map_zero_eq_one]
  have hsub : (ψ (r * y) - 1) ^ p = 0 := by
    rw [sub_pow_char, hpow, one_pow, sub_self]
  exact hy (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub))

/-- **Schur commutant theorem for the discrete Schrödinger representation**: over a finite
commutative ring $R$ and an integral domain $k$ with a primitive character $\psi : R \to k$, every
$k$-linear endomorphism $T$ of $(R \to k)$ intertwining `schrodingerRep ψ` is a unique scalar
multiple of the identity. -/
theorem eq_smul_id_of_intertwining_schrodingerRep {R k : Type*} [CommRing R] [Finite R]
    [CommRing k] [IsDomain k] {ψ : AddChar R k} (hψ : ψ.IsPrimitive)
    {T : (R → k) →ₗ[k] (R → k)}
    (hT : ∀ g : HeisenbergGroup R, T ∘ₗ schrodingerRep ψ g = schrodingerRep ψ g ∘ₗ T) :
    ∃! c : k, T = c • LinearMap.id := by
  classical
  cases nonempty_fintype R
  have hoff : ∀ s t : R, t ≠ s → T (Pi.single s 1) t = 0 := fun s t hts ↦ by
    have hst : s - t ≠ 0 := sub_ne_zero.mpr hts.symm
    obtain ⟨y, hy⟩ := AddChar.ne_one_iff.mp (hψ hst)
    rw [AddChar.mulShift_apply] at hy
    have hrel := congrFun (DFunLike.congr_fun (hT ⟨0, y, 0⟩) (Pi.single s 1)) t
    simp only [LinearMap.coe_comp, Function.comp_apply, schrodingerRep_mk_zero_single, map_smul,
      Pi.smul_apply, smul_eq_mul, schrodingerRep_apply, zero_add, add_zero] at hrel
    have hzero : (ψ (s * y) - ψ (t * y)) * T (Pi.single s 1) t = 0 := by
      rw [sub_mul, hrel, sub_self]
    have hne : ψ (s * y) - ψ (t * y) ≠ 0 := by
      intro heq
      have h1 : ψ (s * y) * ψ (-(t * y)) = ψ (t * y) * ψ (-(t * y)) := by
        rw [sub_eq_zero.mp heq]
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, add_neg_cancel,
        AddChar.map_zero_eq_one, show s * y + -(t * y) = (s - t) * y by ring] at h1
      exact hy h1
    exact (mul_eq_zero.mp hzero).resolve_left hne
  have hdiag_vec : ∀ s : R, T (Pi.single s 1) = T (Pi.single s 1) s • Pi.single s 1 := fun s ↦ by
    ext t
    by_cases hts : t = s
    · subst hts
      simp
    · simp [hoff s t hts, Pi.single_eq_of_ne hts]
  have hconst : ∀ x : R, T (Pi.single x 1) x = T (Pi.single 0 1) 0 := fun x ↦ by
    have hrel := congrFun (DFunLike.congr_fun (hT ⟨-x, 0, 0⟩) (Pi.single 0 1)) x
    simpa [schrodingerRep_mk_right_zero_single] using hrel
  refine ⟨T (Pi.single 0 1) 0, LinearMap.ext fun φ ↦ ?_, fun c hc ↦ ?_⟩
  · have hsum : ∑ s : R, T (φ s • Pi.single s 1) =
        ∑ s : R, T (Pi.single 0 1) 0 • (φ s • Pi.single s 1) :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [map_smul, hdiag_vec, hconst, smul_comm (φ s) (T (Pi.single 0 1) 0)]
    conv_lhs => rw [← sum_pi_single_smul φ]
    rw [map_sum, hsum, ← Finset.smul_sum, sum_pi_single_smul, LinearMap.smul_apply,
      LinearMap.id_apply]
  · have hval := congrFun (DFunLike.congr_fun hc (Pi.single 0 1)) 0
    simpa using hval.symm

/-- Existence form of Schur's lemma for `PaperLib.HeisenbergGroup.schrodingerRep`: every
$H(R)$-intertwining $k$-linear endomorphism of $(R \to k)$ is scalar. -/
theorem exists_smul_id_of_intertwining_schrodingerRep {R k : Type*} [CommRing R] [Finite R]
    [CommRing k] [IsDomain k] {ψ : AddChar R k} (hψ : ψ.IsPrimitive)
    {T : (R → k) →ₗ[k] (R → k)}
    (hT : ∀ g : HeisenbergGroup R, T ∘ₗ schrodingerRep ψ g = schrodingerRep ψ g ∘ₗ T) :
    ∃ c : k, T = c • LinearMap.id :=
  (eq_smul_id_of_intertwining_schrodingerRep hψ hT).exists

/-- Over any ring $R$ and nontrivial commutative semiring $k$, the underlying module
`(schrodingerRep ψ).asModule` of the Schrödinger representation is nontrivial. -/
instance instNontrivialAsModuleSchrodingerRep {R k : Type*} [Ring R] [CommSemiring k]
    [Nontrivial k] (ψ : AddChar R k) :
    Nontrivial (schrodingerRep ψ).asModule :=
  (schrodingerRep ψ).asModuleEquiv.toEquiv.nontrivial

/-- **Discrete Stone–von Neumann irreducibility (submodule form)**: for a finite commutative ring
$R$, a field $K$, and a primitive additive character $\psi : R \to K$, every $H(R)$-invariant
$K$-subspace of $(R \to K)$ is either $\bot$ or $\top$. -/
theorem eq_bot_or_eq_top_of_schrodingerRep_invariant {R K : Type*} [CommRing R] [Finite R]
    [Field K] {ψ : AddChar R K} (hψ : ψ.IsPrimitive) (W : Submodule K (R → K))
    (hW : ∀ (g : HeisenbergGroup R), ∀ φ ∈ W, schrodingerRep ψ g φ ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  cases nonempty_fintype R
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · refine Or.inr ?_
    have hex : ∃ φ ∈ W, φ ≠ 0 := by
      contrapose! hbot
      rw [eq_bot_iff]
      intro φ hφ
      rw [Submodule.mem_bot]
      exact hbot φ hφ
    obtain ⟨φ, hφW, hφ0⟩ := hex
    obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hφ0
    let φ' : R → K := ∑ y : R, ψ (-(s₀ * y)) • schrodingerRep ψ ⟨0, y, 0⟩ φ
    have hφ'W : φ' ∈ W :=
      W.sum_mem fun y _ ↦ W.smul_mem (ψ (-(s₀ * y))) (hW ⟨0, y, 0⟩ φ hφW)
    have hφ'_eq : φ' = ((Fintype.card R : K) * φ s₀) • Pi.single s₀ 1 := by
      ext t
      have hpt : φ' t = (∑ y : R, ψ ((t - s₀) * y)) * φ t := by
        simp only [φ', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, schrodingerRep_apply,
          zero_add, add_zero, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← mul_assoc, ← AddChar.map_add_eq_mul, show -(s₀ * y) + t * y = (t - s₀) * y by ring]
      rw [hpt]
      by_cases hts₀ : t = s₀
      · subst hts₀
        simp
      · have hne : t - s₀ ≠ 0 := sub_ne_zero.mpr hts₀
        have hsum0 : ∑ y : R, ψ ((t - s₀) * y) = 0 := by
          simpa [AddChar.mulShift_apply] using AddChar.sum_eq_zero_of_ne_one (hψ hne)
        simp [hsum0, Pi.single_eq_of_ne hts₀]
    let c : K := (Fintype.card R : K) * φ s₀
    have hc : c ≠ 0 := mul_ne_zero (card_cast_ne_zero_of_isPrimitive hψ) hs₀
    have hδs₀ : Pi.single s₀ (1 : K) ∈ W := by
      have hsmul : c⁻¹ • φ' ∈ W := W.smul_mem c⁻¹ hφ'W
      rwa [hφ'_eq, smul_smul, inv_mul_cancel₀ hc, one_smul] at hsmul
    have hδ : ∀ s : R, Pi.single s (1 : K) ∈ W := fun s ↦ by
      have hshift := hW ⟨s₀ - s, 0, 0⟩ (Pi.single s₀ 1) hδs₀
      rwa [schrodingerRep_mk_right_zero_single, sub_sub_cancel] at hshift
    rw [eq_top_iff]
    intro f _
    rw [← sum_pi_single_smul f]
    exact W.sum_mem fun s _ ↦ W.smul_mem (f s) (hδ s)

/-- **Discrete Stone–von Neumann irreducibility (`IsSimpleModule` form)**: for a finite commutative
ring $R$, a field $K$, and a primitive additive character $\psi : R \to K$, the Schrödinger
representation `(schrodingerRep ψ).asModule` is a simple `MonoidAlgebra K (HeisenbergGroup R)`
module. -/
theorem isSimpleModule_asModule_schrodingerRep {R K : Type*} [CommRing R] [Finite R] [Field K]
    {ψ : AddChar R K} (hψ : ψ.IsPrimitive) :
    IsSimpleModule (MonoidAlgebra K (HeisenbergGroup R)) (schrodingerRep ψ).asModule := by
  rw [isSimpleModule_iff]
  refine ⟨fun U ↦ ?_⟩
  let e := (schrodingerRep ψ).asModuleEquiv
  let W : Submodule K (R → K) := (U.restrictScalars K).map e.toLinearMap
  have hW : ∀ (g : HeisenbergGroup R), ∀ φ ∈ W, schrodingerRep ψ g φ ∈ W := by
    rintro g _ ⟨v, hv, rfl⟩
    refine ⟨MonoidAlgebra.of K (HeisenbergGroup R) g • v, U.smul_mem _ hv, ?_⟩
    simp only [e, LinearEquiv.coe_coe, Representation.asModuleEquiv_map_smul,
      Representation.asAlgebraHom_of]
  rcases eq_bot_or_eq_top_of_schrodingerRep_invariant hψ W hW with hbot | htop
  · refine Or.inl (eq_bot_iff.mpr fun v hv ↦ ?_)
    have hmem : e v ∈ W := ⟨v, hv, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact e.injective (hmem.trans (map_zero e).symm)
  · refine Or.inr (eq_top_iff.mpr fun v _ ↦ ?_)
    have hmem : e v ∈ W := by
      rw [htop]
      exact Submodule.mem_top
    rcases hmem with ⟨u, hu, heq⟩
    exact e.injective heq ▸ hu

end TraceAndIrreducibility

/-! ### Moyal–Plancherel trace formula and Weyl quantization equivalence -/

section MoyalPlancherel

/-- **Moyal–Plancherel trace formula**: for a finite commutative ring $R$, an integral domain $k$,
and a primitive additive character $\psi : R \to k$,
$\mathrm{Tr}_k(W_\psi(F_1) \circ W_\psi(F_2)) =
|R| \sum_{(x, y) \in R \times R} F_1(x, y)\,F_2(-x, -y)\,\psi(-x y)$. -/
theorem trace_weylOperator_comp {R k : Type*} [CommRing R] [Fintype R] [CommRing k] [IsDomain k]
    {ψ : AddChar R k} (hψ : ψ.IsPrimitive) (F₁ F₂ : R × R → k) :
    LinearMap.trace k (R → k) (weylOperator ψ F₁ ∘ₗ weylOperator ψ F₂) =
      (Fintype.card R : k) * ∑ p : R × R, F₁ p * F₂ (-p) * ψ (-(p.1 * p.2)) := by
  classical
  rw [← Module.End.mul_eq_comp, weylOperator_apply, weylOperator_apply, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, ← map_mul (schrodingerRep ψ)]
  rw [map_sum]
  simp_rw [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.sum_eq_single (-p)]
  · have hprod :
        (⟨p.1, p.2, 0⟩ : HeisenbergGroup R) * ⟨(-p).1, (-p).2, 0⟩ = ⟨0, 0, -(p.1 * p.2)⟩ := by
      ext <;> simp
    have hcent :
        (⟨0, 0, -(p.1 * p.2)⟩ : HeisenbergGroup R) ∈ Subgroup.center (HeisenbergGroup R) := by
      rw [center_eq_zAxis, mem_zAxis_iff]
      exact ⟨rfl, rfl⟩
    rw [hprod, trace_schrodingerRep_of_mem_center ψ hcent]
    ring
  · intro q hqne
    have hnot :
        (⟨p.1, p.2, 0⟩ : HeisenbergGroup R) * ⟨q.1, q.2, 0⟩ ∉
          Subgroup.center (HeisenbergGroup R) := by
      rw [center_eq_zAxis, mem_zAxis_iff]
      rintro ⟨hx, hy⟩
      simp only [mul_x, mul_y] at hx hy
      exact hqne (Prod.ext (eq_neg_of_add_eq_zero_right hx) (eq_neg_of_add_eq_zero_right hy))
    rw [trace_schrodingerRep_of_not_mem_center hψ hnot, mul_zero]

/-- Over a finite commutative ring $R$ and an integral domain $k$ with a primitive character
$\psi : R \to k$, the Weyl quantization map `weylOperator ψ` is injective. -/
theorem weylOperator_injective {R k : Type*} [CommRing R] [Fintype R] [CommRing k] [IsDomain k]
    {ψ : AddChar R k} (hψ : ψ.IsPrimitive) :
    Function.Injective (weylOperator ψ) := by
  classical
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro F hF
  rw [LinearMap.mem_ker] at hF
  rw [Submodule.mem_bot]
  ext p₀
  let δ : R × R → k := Pi.single (-p₀) 1
  have htr := trace_weylOperator_comp hψ F δ
  rw [hF, LinearMap.zero_comp, map_zero] at htr
  have hsum :
      ∑ p : R × R, F p * δ (-p) * ψ (-(p.1 * p.2)) = F p₀ * ψ (-(p₀.1 * p₀.2)) := by
    rw [Fintype.sum_eq_single p₀]
    · simp [δ]
    · intro p hp
      have hneg : -p ≠ -p₀ := fun h ↦ hp (neg_inj.mp h)
      simp [δ, Pi.single_eq_of_ne hneg]
  rw [hsum] at htr
  have hψ_unit : ψ (-(p₀.1 * p₀.2)) * ψ (p₀.1 * p₀.2) = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have hψ_ne : ψ (-(p₀.1 * p₀.2)) ≠ 0 := left_ne_zero_of_mul_eq_one hψ_unit
  have hprod0 : F p₀ * ψ (-(p₀.1 * p₀.2)) = 0 :=
    (mul_eq_zero.mp htr.symm).resolve_left (card_cast_ne_zero_of_isPrimitive hψ)
  exact (mul_eq_zero.mp hprod0).resolve_right hψ_ne

/-- Over a finite commutative ring $R$ and a field $K$ with a primitive additive character
$\psi : R \to K$, the Weyl quantization map `weylOperator ψ` is bijective. -/
theorem weylOperator_bijective {R K : Type*} [CommRing R] [Fintype R] [Field K]
    {ψ : AddChar R K} (hψ : ψ.IsPrimitive) :
    Function.Bijective (weylOperator ψ) := by
  classical
  have hinj : Function.Injective (weylOperator ψ) := weylOperator_injective hψ
  let eMat : Matrix R R K ≃ₗ[K] (R × R → K) :=
    { toFun := fun M p ↦ M p.1 p.2
      invFun := fun F i j ↦ F (i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hdim :
      Module.finrank K (R × R → K) = Module.finrank K ((R → K) →ₗ[K] (R → K)) :=
    ((LinearMap.toMatrix (Pi.basisFun K R) (Pi.basisFun K R)).trans eMat).finrank_eq.symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- **Weyl quantization linear equivalence**: over a finite commutative ring $R$ and a field $K$
with a primitive additive character $\psi : R \to K$, `weylOperator ψ` is a $K$-linear isomorphism
$(R \times R \to K) \simeq_K \mathrm{End}_K(R \to K)$. -/
noncomputable def weylLinearEquiv {R K : Type*} [CommRing R] [Fintype R] [Field K]
    {ψ : AddChar R K} (hψ : ψ.IsPrimitive) :
    (R × R → K) ≃ₗ[K] ((R → K) →ₗ[K] (R → K)) :=
  LinearEquiv.ofBijective (weylOperator ψ) (weylOperator_bijective hψ)

/-- Explicit definition of `PaperLib.HeisenbergGroup.weylLinearEquiv` in terms of
`LinearEquiv.ofBijective` and `weylOperator`. -/
theorem weylLinearEquiv_def {R K : Type*} [CommRing R] [Fintype R] [Field K]
    {ψ : AddChar R K} (hψ : ψ.IsPrimitive) :
    weylLinearEquiv hψ = LinearEquiv.ofBijective (weylOperator ψ) (weylOperator_bijective hψ) := by
  rfl

/-- Applying `PaperLib.HeisenbergGroup.weylLinearEquiv` coincides with `weylOperator ψ`. -/
@[simp, grind =]
theorem weylLinearEquiv_apply {R K : Type*} [CommRing R] [Fintype R] [Field K]
    {ψ : AddChar R K} (hψ : ψ.IsPrimitive) (F : R × R → K) :
    weylLinearEquiv hψ F = weylOperator ψ F := by
  rfl

/-- Moyal–Weyl trace inversion formula for the inverse of
`PaperLib.HeisenbergGroup.weylLinearEquiv`:
$(W_\psi^{-1} A)(x, y) = |R|^{-1}\,\psi(x y)\,\mathrm{Tr}_K(A \circ \pi_\psi(-x, -y, 0))$. -/
@[simp]
theorem weylLinearEquiv_symm_apply {R K : Type*} [CommRing R] [Fintype R] [Field K]
    {ψ : AddChar R K} (hψ : ψ.IsPrimitive) (A : (R → K) →ₗ[K] (R → K)) (p : R × R) :
    (weylLinearEquiv hψ).symm A p =
      (Fintype.card R : K)⁻¹ * ψ (p.1 * p.2) *
        LinearMap.trace K (R → K) (A ∘ₗ schrodingerRep ψ ⟨-p.1, -p.2, 0⟩) := by
  classical
  let F : R × R → K := (weylLinearEquiv hψ).symm A
  let δ : R × R → K := Pi.single (-p) 1
  have hAF : A = weylOperator ψ F :=
    ((weylLinearEquiv hψ).apply_symm_apply A).symm.trans (weylLinearEquiv_apply hψ F)
  have hsingle : weylOperator ψ δ = schrodingerRep ψ ⟨-p.1, -p.2, 0⟩ := by
    rw [weylOperator_apply, Fintype.sum_eq_single (-p)]
    · simp [δ]
    · intro q hq
      simp [δ, Pi.single_eq_of_ne hq]
  have htr := trace_weylOperator_comp hψ F δ
  rw [← hAF, hsingle] at htr
  have hsum :
      ∑ q : R × R, F q * δ (-q) * ψ (-(q.1 * q.2)) = F p * ψ (-(p.1 * p.2)) := by
    rw [Fintype.sum_eq_single p]
    · simp [δ]
    · intro q hq
      have hneg : -q ≠ -p := fun h ↦ hq (neg_inj.mp h)
      simp [δ, Pi.single_eq_of_ne hneg]
  rw [hsum] at htr
  have hcard : (Fintype.card R : K) ≠ 0 := card_cast_ne_zero_of_isPrimitive hψ
  have hψ_cancel : ψ (-(p.1 * p.2)) * ψ (p.1 * p.2) = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  rw [htr]
  calc
    F p = F p * (ψ (-(p.1 * p.2)) * ψ (p.1 * p.2)) := by rw [hψ_cancel, mul_one]
    _ = ((Fintype.card R : K)⁻¹ * (Fintype.card R : K)) *
          (F p * ψ (-(p.1 * p.2)) * ψ (p.1 * p.2)) := by
      rw [inv_mul_cancel₀ hcard, one_mul]
      ring
    _ = (Fintype.card R : K)⁻¹ * ψ (p.1 * p.2) *
          ((Fintype.card R : K) * (F p * ψ (-(p.1 * p.2)))) := by ring

end MoyalPlancherel

end HeisenbergGroup

end PaperLib
