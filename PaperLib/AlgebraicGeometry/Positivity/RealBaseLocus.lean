module

public import PaperLib.AlgebraicGeometry.Positivity.AmpleModulo
public import PaperLib.AlgebraicGeometry.Divisor.Pullback.RatCartier
public import PaperLib.AlgebraicGeometry.VectorBundle.EtaleVectorBundleDescent.FrobeniusPeriodicBundle
public import TauCeti.AlgebraicGeometry.Morphisms.Epi

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

/-!
# Frobenius Base-Locus Invariance and Birkar's Real Augmented Base Locus

Frobenius invariance and squeeze reduction for stable and rational base loci, Birkar's real
augmented base locus $\mathbf{B}_+(\xi)$ on $\mathbb{R} \otimes_{\mathbb{Z}} \mathrm{Pic}(X)$ with
floor-rounding characterization, Cartier/real-Cartier Picard bridges, finite-pullback reduction, and
`[Nontrivial]` separation witnesses on $\mathbb{P}^1_K$.

## Main declarations

- `AlgebraicGeometry.Scheme.Hom.epi_of_surjective_of_isReduced`
- `TauCeti.AlgebraicGeometry.LineBundleClass.stableBaseLocus_pullback_frobenius`,
  `qStableBaseLocus_qPullback_frobenius`, `augmentedBaseLocus_qPullback_frobenius`,
  `stableBaseLocus_pullback_eq_of_comp`, `stableBaseLocus_pullback_eq_of_comp_eq_frobenius`
- `TauCeti.AlgebraicGeometry.LineBundleClass.toRealPicard`, `rPullback`, `IsRAmple`,
  `rAugmentedBaseLocus`, `rAugmentedBaseLocus_toRealPicard`, `exists_sum_smul_isAmple`,
  `rAugmentedBaseLocus_eq_iInter_floor`, `rAugmentedBaseLocus_rPullback_eq_of_isFinite`
- `TauCeti.AlgebraicGeometry.Scheme.RatCartierDivisor.toQPicard`,
  `TauCeti.AlgebraicGeometry.Scheme.RealCartierDivisor.toRealPicard`,
  `TauCeti.AlgebraicGeometry.Scheme.RealCartierDivisor.rAugmentedBaseLocus_pullback_eq_of_isFinite`
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct

universe u

/-! ### Part 1: Epimorphisms of Reduced Schemes -/

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

/-- A surjective morphism into a reduced scheme is injective on sections over every open subset. -/
theorem app_injective_of_surjective_of_isReduced [IsReduced Y] (f : X ⟶ Y) [Surjective f]
    (U : Y.Opens) : Function.Injective (f.app U) := by
  rw [injective_iff_map_eq_zero]; intro s hs; apply eq_zero_of_basicOpen_eq_bot s
  have hpre : f ⁻¹ᵁ Y.basicOpen s = ⊥ := by
    rw [Scheme.preimage_basicOpen, hs, Scheme.basicOpen_zero]
  ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ False.elim hy⟩
  obtain ⟨x, rfl⟩ := f.surjective y; have hx : x ∈ f ⁻¹ᵁ Y.basicOpen s := hy; rwa [hpre] at hx

/-- A surjective morphism into a reduced scheme is an epimorphism in the category of schemes. -/
theorem epi_of_surjective_of_isReduced [IsReduced Y] (f : X ⟶ Y) [Surjective f] : Epi f :=
  epi_of_surjective_of_app_injective f (app_injective_of_surjective_of_isReduced f)

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-! ### Part 2: Frobenius Invariance, Squeeze Lemma, and Height-One Pullback Invariance -/

namespace LineBundleClass

open PaperLib.AlgebraicGeometry.LineBundleClass
  (qPullback qPullback_tmul qPullback_comp qStableBaseLocus_qPullback_subset)

variable {X Y Z : Scheme.{u}}

private lemma preimage_frobenius_eq {p : ℕ} [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (S : Set X) :
    X.frobenius p hX ⁻¹' S = S := by
  ext x; change X.frobenius p hX x ∈ S ↔ x ∈ S; rw [Scheme.frobenius_apply]

/-- Ampleness is invariant under pullback along the absolute Frobenius morphism. -/
theorem isAmple_pullback_frobenius_iff {p : ℕ} [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (a : LineBundleClass X) : (pullback (X.frobenius p hX) a).IsAmple ↔ a.IsAmple := by
  rw [PaperLib.AlgebraicGeometry.LineBundleClass.pullback_frobenius,
    isAmple_pow_iff (Fact.out : Nat.Prime p).pos]

/-- Frobenius invariance of `stableBaseLocus`: $\mathbf{B}(F_X^* a) = F_X^{-1}(\mathbf{B}(a))$. -/
theorem stableBaseLocus_pullback_frobenius {p : ℕ} [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (a : LineBundleClass X) :
    (pullback (X.frobenius p hX) a).stableBaseLocus = X.frobenius p hX ⁻¹' a.stableBaseLocus := by
  rw [PaperLib.AlgebraicGeometry.LineBundleClass.pullback_frobenius,
    stableBaseLocus_pow_eq a (Fact.out : Nat.Prime p).pos, preimage_frobenius_eq]

/-- Action of rational Picard pullback along the absolute Frobenius: $F_X^* \xi = p \cdot \xi$. -/
@[simp, grind =]
theorem qPullback_frobenius {p : ℕ} [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) : qPullback (X.frobenius p hX) ξ = p • ξ := by
  induction ξ using TensorProduct.inductionOn with
  | tmul q g =>
    obtain ⟨a, rfl⟩ := Additive.ofMul.surjective g
    rw [qPullback_tmul, PaperLib.AlgebraicGeometry.LineBundleClass.pullback_frobenius,
      ofMul_pow, TensorProduct.tmul_smul]
  | add x y ihx ihy => rw [map_add, ihx, ihy, smul_add]

/-- Frobenius invariance of rational stable base loci:
$\mathbf{B}(F_X^* \xi) = F_X^{-1}(\mathbf{B}(\xi))$. -/
theorem qStableBaseLocus_qPullback_frobenius {p : ℕ} [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    qStableBaseLocus (qPullback (X.frobenius p hX) ξ) =
      X.frobenius p hX ⁻¹' qStableBaseLocus ξ := by
  rw [qPullback_frobenius, ← Nat.cast_smul_eq_nsmul ℚ,
    qStableBaseLocus_smul_of_pos (Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos),
    preimage_frobenius_eq]

/-- Frobenius invariance of `augmentedBaseLocus`:
$\mathbf{B}_+(F_X^* \xi) = F_X^{-1}(\mathbf{B}_+(\xi))$. -/
theorem augmentedBaseLocus_qPullback_frobenius {p : ℕ} [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    augmentedBaseLocus (qPullback (X.frobenius p hX) ξ) =
      X.frobenius p hX ⁻¹' augmentedBaseLocus ξ := by
  rw [qPullback_frobenius, ← Nat.cast_smul_eq_nsmul ℚ,
    augmentedBaseLocus_smul_of_pos (Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos),
    preimage_frobenius_eq]

/-- **Squeeze lemma for stable base loci**: for $Z \xrightarrow{g} X \xrightarrow{f} Y$ with $g$
surjective, $\mathbf{B}((g \gg f)^* a) = (g \gg f)^{-1}(\mathbf{B}(a))$ implies
$\mathbf{B}(f^* a) = f^{-1}(\mathbf{B}(a))$. -/
theorem stableBaseLocus_pullback_eq_of_comp (g : Z ⟶ X) (f : X ⟶ Y) [Surjective g]
    (a : LineBundleClass Y)
    (h : (pullback (g ≫ f) a).stableBaseLocus = (g ≫ f) ⁻¹' a.stableBaseLocus) :
    (pullback f a).stableBaseLocus = f ⁻¹' a.stableBaseLocus := by
  refine Set.Subset.antisymm (stableBaseLocus_pullback_subset f a) fun x hx ↦ ?_
  obtain ⟨z, rfl⟩ := g.surjective x
  exact stableBaseLocus_pullback_subset g (pullback f a) (by rw [pullback_comp, h]; exact hx)

/-- **Squeeze lemma for rational stable base loci**: for $Z \xrightarrow{g} X \xrightarrow{f} Y$
with $g$ surjective, $\mathbf{B}((g \gg f)^* \xi) = (g \gg f)^{-1}(\mathbf{B}(\xi))$ implies
$\mathbf{B}(f^* \xi) = f^{-1}(\mathbf{B}(\xi))$. -/
theorem qStableBaseLocus_qPullback_eq_of_comp (g : Z ⟶ X) (f : X ⟶ Y) [Surjective g]
    (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass Y))
    (h : qStableBaseLocus (qPullback (g ≫ f) ξ) = (g ≫ f) ⁻¹' qStableBaseLocus ξ) :
    qStableBaseLocus (qPullback f ξ) = f ⁻¹' qStableBaseLocus ξ := by
  refine Set.Subset.antisymm (qStableBaseLocus_qPullback_subset f ξ) fun x hx ↦ ?_
  obtain ⟨z, rfl⟩ := g.surjective x
  exact qStableBaseLocus_qPullback_subset g (qPullback f ξ)
    (by rw [← LinearMap.comp_apply, ← qPullback_comp, h]; exact hx)

/-- If $g : X \to Z$ is epic and $g \gg i = F_X$ in characteristic $p$, then $i \gg g = F_Z$. -/
theorem comp_eq_frobenius_of_comp_eq_frobenius (g : X ⟶ Z) (i : Z ⟶ X) [Epi g] {p : ℕ}
    [Fact p.Prime] (hZ : (p : Γ(Z, ⊤)) = 0) (hX : (p : Γ(X, ⊤)) = 0)
    (hgi : g ≫ i = X.frobenius p hX) : i ≫ g = Z.frobenius p hZ := by
  rw [← cancel_epi g, ← Category.assoc, hgi, Scheme.frobenius_naturality hX hZ g]

/-- **Height-one pullback invariance of `stableBaseLocus`**: if $g : X \to Z$ is epic, $i$ is
surjective, and $g \gg i = F_X$, then $\mathbf{B}(g^* a) = g^{-1}(\mathbf{B}(a))$. -/
theorem stableBaseLocus_pullback_eq_of_comp_eq_frobenius (g : X ⟶ Z) (i : Z ⟶ X) [Epi g]
    [Surjective i] {p : ℕ} [Fact p.Prime] (hZ : (p : Γ(Z, ⊤)) = 0) (hX : (p : Γ(X, ⊤)) = 0)
    (hgi : g ≫ i = X.frobenius p hX) (a : LineBundleClass Z) :
    (pullback g a).stableBaseLocus = g ⁻¹' a.stableBaseLocus := by
  refine stableBaseLocus_pullback_eq_of_comp i g a ?_
  rw [comp_eq_frobenius_of_comp_eq_frobenius g i hZ hX hgi, stableBaseLocus_pullback_frobenius]

/-- **Height-one pullback invariance of `qStableBaseLocus`**: if $g : X \to Z$ is epic, $i$ is
surjective, and $g \gg i = F_X$, then $\mathbf{B}(g^* \xi) = g^{-1}(\mathbf{B}(\xi))$. -/
theorem qStableBaseLocus_qPullback_eq_of_comp_eq_frobenius (g : X ⟶ Z) (i : Z ⟶ X) [Epi g]
    [Surjective i] {p : ℕ} [Fact p.Prime] (hZ : (p : Γ(Z, ⊤)) = 0) (hX : (p : Γ(X, ⊤)) = 0)
    (hgi : g ≫ i = X.frobenius p hX) (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass Z)) :
    qStableBaseLocus (qPullback g ξ) = g ⁻¹' qStableBaseLocus ξ := by
  refine qStableBaseLocus_qPullback_eq_of_comp i g ξ ?_
  rw [comp_eq_frobenius_of_comp_eq_frobenius g i hZ hX hgi, qStableBaseLocus_qPullback_frobenius]

/-! ### Part 3: Real Picard Classes, $\mathbb{R}$-Ampleness, and Real Augmented Base Locus -/

/-- Canonical $\mathbb{Q}$-linear scalar extension from rational to real Picard classes. -/
noncomputable def toRealPicard :
    (ℚ ⊗[ℤ] Additive (LineBundleClass X)) →ₗ[ℚ] (ℝ ⊗[ℤ] Additive (LineBundleClass X)) where
  toFun := TensorProduct.map ((Algebra.linearMap ℚ ℝ).restrictScalars ℤ) LinearMap.id
  map_add' := map_add _
  map_smul' q x := by
    induction x using TensorProduct.inductionOn with
    | tmul r g =>
      simp only [RingHom.id_apply, TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.map_tmul,
        LinearMap.restrictScalars_apply, Algebra.linearMap_apply, LinearMap.id_coe, id_eq]
      change ((q * r : ℚ) : ℝ) ⊗ₜ[ℤ] g = (q • (r : ℝ)) ⊗ₜ[ℤ] g; rw [Rat.smul_def, Rat.cast_mul]
    | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]

/-- Definitional evaluation of `LineBundleClass.toRealPicard`. -/
theorem toRealPicard_apply (ζ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) : toRealPicard ζ =
    TensorProduct.map ((Algebra.linearMap ℚ ℝ).restrictScalars ℤ) LinearMap.id ζ := by rfl

/-- Action of `toRealPicard` on a pure tensor $q \otimes g$. -/
@[simp, grind =]
theorem toRealPicard_tmul (q : ℚ) (g : Additive (LineBundleClass X)) :
    toRealPicard (q ⊗ₜ[ℤ] g) = (q : ℝ) ⊗ₜ[ℤ] g := by rfl

/-- The $\mathbb{R}$-linear pullback map on real Picard classes induced by $f : Y \to X$. -/
noncomputable def rPullback (f : Y ⟶ X) :
    (ℝ ⊗[ℤ] Additive (LineBundleClass X)) →ₗ[ℝ] (ℝ ⊗[ℤ] Additive (LineBundleClass Y)) :=
  LinearMap.baseChange ℝ (MonoidHom.toAdditive (pullbackHom f)).toIntLinearMap

/-- Definitional unfolding of `LineBundleClass.rPullback`. -/
theorem rPullback_def (f : Y ⟶ X) : rPullback f =
    LinearMap.baseChange ℝ (MonoidHom.toAdditive (pullbackHom f)).toIntLinearMap := by rfl

/-- Action of `rPullback f` on a pure tensor $r \otimes [L]$. -/
@[simp, grind =]
theorem rPullback_tmul (f : Y ⟶ X) (r : ℝ) (a : LineBundleClass X) :
    rPullback f (r ⊗ₜ[ℤ] Additive.ofMul a) = r ⊗ₜ[ℤ] Additive.ofMul (pullback f a) := by
  rw [rPullback_def, LinearMap.baseChange_tmul]
  exact congrArg (r ⊗ₜ[ℤ] Additive.ofMul ·) (pullbackHom_apply f a)

/-- Real Picard pullback along the identity morphism is the identity map. -/
@[simp]
theorem rPullback_id (X : Scheme.{u}) : rPullback (𝟙 X) = LinearMap.id (R := ℝ) := by
  refine LinearMap.restrictScalars_injective ℤ (TensorProduct.ext' fun r g ↦ ?_)
  obtain ⟨a, rfl⟩ := Additive.ofMul.surjective g
  change rPullback (𝟙 X) (r ⊗ₜ[ℤ] Additive.ofMul a) = r ⊗ₜ[ℤ] Additive.ofMul a; simp [pullback_id]

/-- Contravariant functoriality of real Picard pullback under composition. -/
theorem rPullback_comp (f : Z ⟶ Y) (g : Y ⟶ X) :
    rPullback (f ≫ g) = (rPullback f).comp (rPullback g) := by
  refine LinearMap.restrictScalars_injective ℤ (TensorProduct.ext' fun r h ↦ ?_)
  obtain ⟨a, rfl⟩ := Additive.ofMul.surjective h
  change rPullback (f ≫ g) (r ⊗ₜ[ℤ] Additive.ofMul a) =
    rPullback f (rPullback g (r ⊗ₜ[ℤ] Additive.ofMul a)); simp [pullback_comp]

/-- Real Picard pullback commutes with `toRealPicard` and `qPullback`. -/
@[simp, grind =]
theorem rPullback_toRealPicard (f : Y ⟶ X) (ζ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    rPullback f (toRealPicard ζ) = toRealPicard (qPullback f ζ) := by
  induction ζ using TensorProduct.inductionOn with
  | tmul q g =>
    obtain ⟨a, rfl⟩ := Additive.ofMul.surjective g
    rw [toRealPicard_tmul, rPullback_tmul, qPullback_tmul, toRealPicard_tmul]
  | add u v ihu ihv => rw [map_add, map_add, ihu, ihv, map_add, map_add]

/-- A real Picard class $\alpha \in \mathbb{R} \otimes_{\mathbb{Z}} \mathrm{Pic}(X)$ is
**$\mathbb{R}$-ample** (`IsRAmple`) if it is a nonempty finite positive real linear combination
$\sum_{i=1}^n r_i (1 \otimes A_i)$ ($n > 0$, $r_i > 0$) of ample line-bundle classes $A_i$. -/
def IsRAmple (α : ℝ ⊗[ℤ] Additive (LineBundleClass X)) : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (r : Fin n → ℝ) (A : Fin n → LineBundleClass X),
    (∀ i, 0 < r i) ∧ (∀ i, (A i).IsAmple) ∧
      α = ∑ i : Fin n, r i • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (A i))

/-- Definitional unfolding of `LineBundleClass.IsRAmple`. -/
theorem isRAmple_def (α : ℝ ⊗[ℤ] Additive (LineBundleClass X)) :
    IsRAmple α = (∃ (n : ℕ) (_ : 0 < n) (r : Fin n → ℝ) (A : Fin n → LineBundleClass X),
      (∀ i, 0 < r i) ∧ (∀ i, (A i).IsAmple) ∧
        α = ∑ i : Fin n, r i • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (A i))) := by rfl

/-- Characterization of `LineBundleClass.IsRAmple`. -/
@[grind =]
theorem isRAmple_iff {α : ℝ ⊗[ℤ] Additive (LineBundleClass X)} :
    IsRAmple α ↔ ∃ (n : ℕ) (_ : 0 < n) (r : Fin n → ℝ) (A : Fin n → LineBundleClass X),
      (∀ i, 0 < r i) ∧ (∀ i, (A i).IsAmple) ∧
        α = ∑ i : Fin n, r i • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (A i)) := Iff.rfl

private lemma fin_append_prop {n₁ n₂ : ℕ} {α : Type*} {P : α → Prop} {u : Fin n₁ → α}
    {v : Fin n₂ → α} (hu : ∀ i, P (u i)) (hv : ∀ j, P (v j)) (i : Fin (n₁ + n₂)) :
    P (Fin.append u v i) :=
  Fin.addCases (fun j ↦ by simpa only [Fin.append_left] using hu j)
    (fun j ↦ by simpa only [Fin.append_right] using hv j) i

/-- Any positive real multiple of an ample class is $\mathbb{R}$-ample. -/
theorem IsAmple.isRAmple_smul_tmul {A : LineBundleClass X} (hA : A.IsAmple) {r : ℝ} (hr : 0 < r) :
    IsRAmple (r • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul A)) :=
  ⟨1, Nat.one_pos, fun _ ↦ r, fun _ ↦ A, fun _ ↦ hr, fun _ ↦ hA, by simp⟩

/-- The image $1 \otimes A$ of any ample class $A \in \mathrm{Pic}(X)$ is $\mathbb{R}$-ample. -/
theorem IsAmple.isRAmple_tmul {A : LineBundleClass X} (hA : A.IsAmple) :
    IsRAmple ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul A) := by
  simpa only [one_smul] using hA.isRAmple_smul_tmul zero_lt_one

/-- Positive real scaling preserves `IsRAmple`. -/
theorem IsRAmple.smul_of_pos {c : ℝ} (hc : 0 < c) {α : ℝ ⊗[ℤ] Additive (LineBundleClass X)}
    (hα : IsRAmple α) : IsRAmple (c • α) :=
  let ⟨n, hn, r, A, hr, hA, h⟩ := hα
  ⟨n, hn, fun i ↦ c * r i, A, fun i ↦ mul_pos hc (hr i), hA, by
    rw [h]; simp only [Finset.smul_sum, smul_smul]⟩

/-- Addition preserves `IsRAmple`. -/
theorem IsRAmple.add {α β : ℝ ⊗[ℤ] Additive (LineBundleClass X)}
    (hα : IsRAmple α) (hβ : IsRAmple β) : IsRAmple (α + β) := by
  obtain ⟨n₁, hn₁, r₁, A₁, hr₁, hA₁, rfl⟩ := hα; obtain ⟨n₂, _hn₂, r₂, A₂, hr₂, hA₂, rfl⟩ := hβ
  refine ⟨n₁ + n₂, Nat.add_pos_left hn₁ n₂, Fin.append r₁ r₂, Fin.append A₁ A₂,
    fin_append_prop hr₁ hr₂, fin_append_prop hA₁ hA₂, ?_⟩
  rw [Fin.sum_univ_add]; congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;> simp

/-- Adding a nonnegative real multiple of an ample class preserves `IsRAmple`. -/
theorem IsRAmple.add_smul_of_nonneg {α : ℝ ⊗[ℤ] Additive (LineBundleClass X)} (hα : IsRAmple α)
    {c : ℝ} (hc : 0 ≤ c) {A : LineBundleClass X} (hA : A.IsAmple) :
    IsRAmple (α + c • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul A)) := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simpa only [zero_smul, add_zero] using hα
  · exact hα.add (hA.isRAmple_smul_tmul hpos)

/-- Every $\mathbb{R}$-ample class supplies an ample line-bundle class on $X$. -/
theorem IsRAmple.exists_isAmple {α : ℝ ⊗[ℤ] Additive (LineBundleClass X)} (hα : IsRAmple α) :
    ∃ A : LineBundleClass X, A.IsAmple :=
  let ⟨_, hn, _, A, _, hA, _⟩ := hα; ⟨A ⟨0, hn⟩, hA ⟨0, hn⟩⟩

/-- Any scheme carrying an $\mathbb{R}$-ample class is quasi-compact. -/
theorem IsRAmple.compactSpace {α : ℝ ⊗[ℤ] Additive (LineBundleClass X)} (hα : IsRAmple α) :
    CompactSpace X := let ⟨_, hA⟩ := hα.exists_isAmple; hA.compactSpace

/-- Pullback of an $\mathbb{R}$-ample class along a morphism preserving ampleness is
$\mathbb{R}$-ample. -/
theorem IsRAmple.pullback (f : Y ⟶ X)
    (hf : ∀ A : LineBundleClass X, A.IsAmple → (LineBundleClass.pullback f A).IsAmple)
    {α : ℝ ⊗[ℤ] Additive (LineBundleClass X)} (hα : IsRAmple α) : IsRAmple (rPullback f α) :=
  let ⟨n, hn, r, A, hr, hA, h⟩ := hα
  ⟨n, hn, r, fun i ↦ LineBundleClass.pullback f (A i), hr, fun i ↦ hf (A i) (hA i), by
    rw [h]; simp only [map_sum, map_smul, rPullback_tmul]⟩

/-- Pullback of an $\mathbb{R}$-ample class along a finite morphism is $\mathbb{R}$-ample. -/
theorem IsRAmple.pullback_of_isFinite (f : Y ⟶ X) [IsFinite f]
    {α : ℝ ⊗[ℤ] Additive (LineBundleClass X)} (hα : IsRAmple α) : IsRAmple (rPullback f α) :=
  hα.pullback f (fun _ hA ↦ hA.pullback_of_isFinite f)

/-- Pullback of an $\mathbb{R}$-ample class along a closed immersion is $\mathbb{R}$-ample. -/
theorem IsRAmple.pullback_of_isClosedImmersion (f : Y ⟶ X) [IsClosedImmersion f]
    {α : ℝ ⊗[ℤ] Additive (LineBundleClass X)} (hα : IsRAmple α) : IsRAmple (rPullback f α) :=
  hα.pullback f (fun _ hA ↦ hA.pullback_of_isClosedImmersion f)

/-- **Birkar's real augmented base locus** of a real Picard class $\xi$, defined as the
intersection of $\mathbf{B}(\zeta)$ over rational $\zeta$ and $\mathbb{R}$-ample $\alpha$ with
$\xi = \zeta + \alpha$. -/
noncomputable def rAugmentedBaseLocus (ξ : ℝ ⊗[ℤ] Additive (LineBundleClass X)) : Set X :=
  ⋂ (ζ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) (α : ℝ ⊗[ℤ] Additive (LineBundleClass X))
    (_ : IsRAmple α) (_ : ξ = toRealPicard ζ + α), qStableBaseLocus ζ

/-- Definitional unfolding of `LineBundleClass.rAugmentedBaseLocus`. -/
theorem rAugmentedBaseLocus_def (ξ : ℝ ⊗[ℤ] Additive (LineBundleClass X)) :
    rAugmentedBaseLocus ξ = ⋂ (ζ : ℚ ⊗[ℤ] Additive (LineBundleClass X))
      (α : ℝ ⊗[ℤ] Additive (LineBundleClass X)) (_ : IsRAmple α)
      (_ : ξ = toRealPicard ζ + α), qStableBaseLocus ζ := by rfl

/-- Membership characterization for `LineBundleClass.rAugmentedBaseLocus`. -/
@[grind =]
theorem mem_rAugmentedBaseLocus_iff {ξ : ℝ ⊗[ℤ] Additive (LineBundleClass X)} {x : X} :
    x ∈ rAugmentedBaseLocus ξ ↔ ∀ (ζ : ℚ ⊗[ℤ] Additive (LineBundleClass X))
      (α : ℝ ⊗[ℤ] Additive (LineBundleClass X)),
      IsRAmple α → ξ = toRealPicard ζ + α → x ∈ qStableBaseLocus ζ := by
  simp only [rAugmentedBaseLocus_def, Set.mem_iInter]

/-- The real augmented base locus $\mathbf{B}_+(\xi)$ is Zariski closed in $X$. -/
theorem isClosed_rAugmentedBaseLocus (ξ : ℝ ⊗[ℤ] Additive (LineBundleClass X)) :
    IsClosed (rAugmentedBaseLocus ξ) :=
  isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_qStableBaseLocus _

/-- Every $\mathbb{R}$-ample class has empty real augmented base locus. -/
theorem IsRAmple.rAugmentedBaseLocus_eq_empty {α : ℝ ⊗[ℤ] Additive (LineBundleClass X)}
    (hα : IsRAmple α) : rAugmentedBaseLocus α = ∅ :=
  Set.subset_empty_iff.mp fun _ hx ↦ by
    simpa only [qStableBaseLocus_zero] using
      mem_rAugmentedBaseLocus_iff.mp hx 0 α hα (by rw [map_zero, zero_add])

/-- Subadditivity of the real augmented base locus:
$\mathbf{B}_+(\xi_1 + \xi_2) \subseteq \mathbf{B}_+(\xi_1) \cup \mathbf{B}_+(\xi_2)$. -/
theorem rAugmentedBaseLocus_add_subset (ξ₁ ξ₂ : ℝ ⊗[ℤ] Additive (LineBundleClass X)) :
    rAugmentedBaseLocus (ξ₁ + ξ₂) ⊆ rAugmentedBaseLocus ξ₁ ∪ rAugmentedBaseLocus ξ₂ := by
  intro x hx; by_contra hnot
  rw [Set.mem_union, not_or, mem_rAugmentedBaseLocus_iff, mem_rAugmentedBaseLocus_iff] at hnot
  push Not at hnot; obtain ⟨⟨ζ₁, α₁, hα₁, he₁, hx₁⟩, ⟨ζ₂, α₂, hα₂, he₂, hx₂⟩⟩ := hnot
  exact (qStableBaseLocus_add_subset ζ₁ ζ₂ (mem_rAugmentedBaseLocus_iff.mp hx (ζ₁ + ζ₂) (α₁ + α₂)
    (hα₁.add hα₂) (by rw [map_add, he₁, he₂]; abel))).elim hx₁ hx₂

private lemma exists_ratLinearMap_one_and_pos (s : Finset ℝ) (hs : ∀ x ∈ s, 0 < x) :
    ∃ π : ℝ →ₗ[ℚ] ℚ, π 1 = 1 ∧ ∀ x ∈ s, 0 < π x := by
  classical
  let U : Submodule ℚ ℝ := Submodule.span ℚ (insert (1 : ℝ) (s : Set ℝ))
  have h1U : (1 : ℝ) ∈ U := Submodule.subset_span (Set.mem_insert 1 _)
  let v₀ : U := ⟨1, h1U⟩; let t : ℚ →ₗ[ℚ] U := LinearMap.toSpanSingleton ℚ U v₀
  have ht_inj : Function.Injective t := fun q₁ q₂ hq ↦ by
    simpa only [t, LinearMap.toSpanSingleton_apply, SetLike.val_smul, v₀, Rat.smul_def,
      smul_eq_mul, mul_one, Rat.cast_inj] using congrArg (fun u : U ↦ (u : ℝ)) hq
  let L₀ : Submodule ℚ U := LinearMap.range t; obtain ⟨W, hLW⟩ := Submodule.exists_isCompl L₀
  let coord₀ : U →ₗ[ℚ] ℚ := LinearMap.linearProjOfIsCompl W t ht_inj hLW
  let projW : U →ₗ[ℚ] W := W.projectionOnto L₀ hLW.symm
  have _ : FiniteDimensional ℚ U := FiniteDimensional.span_of_finite ℚ (s.finite_toSet.insert 1)
  let b := Module.finBasis ℚ W; let m : ℕ := Module.finrank ℚ W
  have hu_decomp (u : U) : u = coord₀ u • v₀ + (projW u : U) := by
    have hsum := Submodule.projection_add_projection_eq_self hLW u
    obtain ⟨q, hq⟩ := LinearMap.mem_range.mp (Submodule.projection_apply_mem hLW u)
    have hcq : coord₀ u = q := by
      change (LinearEquiv.ofInjective t ht_inj).symm (L₀.projectionOnto W hLW u) = q
      rw [show L₀.projectionOnto W hLW u = ⟨t q, by simp [L₀]⟩ from Subtype.ext hq.symm]
      exact (LinearEquiv.ofInjective t ht_inj).symm_apply_apply q
    rw [← hcq] at hq
    exact (show L₀.projection W hLW u = coord₀ u • v₀ by simpa [t] using hq.symm) ▸ hsum.symm
  let uOf (x : {x // x ∈ s}) : U := ⟨x.1, Submodule.subset_span (Set.mem_insert_of_mem _ x.2)⟩
  let denom (x : {x // x ∈ s}) : ℝ := ∑ j : Fin m, |(b.repr (projW (uOf x)) j : ℝ)| + 1
  have hdenom_pos (x : {x // x ∈ s}) : 0 < denom x :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one
  let δ : ℝ := if h : s.Nonempty then s.attach.inf' h.attach (fun x ↦ x.1 / denom x) else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with h
    · rw [Finset.lt_inf'_iff]; exact fun x _ ↦ div_pos (hs x.1 x.2) (hdenom_pos x)
    · exact zero_lt_one
  choose y hy using fun j : Fin m ↦ (by
    obtain ⟨y, hy₁, hy₂⟩ := exists_rat_btwn
      (show (((b j : W) : U).1 - δ) < ((b j : W) : U).1 + δ by linarith)
    exact ⟨y, abs_lt.mpr ⟨by linarith, by linarith⟩⟩ :
      ∃ y : ℚ, |((b j : W) : U).1 - (y : ℝ)| < δ)
  let f : U →ₗ[ℚ] ℚ := coord₀ + (b.constr ℚ y) ∘ₗ projW
  obtain ⟨V, hUV⟩ := Submodule.exists_isCompl U; let π : ℝ →ₗ[ℚ] ℚ := f ∘ₗ U.projectionOnto V hUV
  have hf_val (u : U) : (u : ℝ) - (f u : ℝ) =
      ∑ j : Fin m, (b.repr (projW u) j : ℝ) * (((b j : W) : U).1 - (y j : ℝ)) := by
    have h1 := congrArg (fun z : U ↦ (z : ℝ)) (hu_decomp u)
    rw [show (projW u : U) = ∑ j : Fin m, b.repr (projW u) j • (b j : U) by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        (congrArg (fun w : W ↦ (w : U)) (b.sum_repr (projW u))).symm] at h1
    have hb : (b.constr ℚ y) (projW u) = ∑ j : Fin m, b.repr (projW u) j * y j := by
      conv_lhs => rw [← b.sum_repr (projW u)]
      simp only [map_sum, map_smul, Module.Basis.constr_basis, smul_eq_mul]; rfl
    rw [show (u : ℝ) = (coord₀ u : ℝ) +
        ∑ j : Fin m, (b.repr (projW u) j : ℝ) * ((b j : W) : U).1 by
      simpa only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul, v₀,
        Rat.smul_def, smul_eq_mul, mul_one] using h1,
      show (f u : ℝ) = (coord₀ u : ℝ) + ∑ j : Fin m, (b.repr (projW u) j : ℝ) * (y j : ℝ) by
      simp only [f, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, hb,
        Rat.cast_add, Rat.cast_sum, Rat.cast_mul],
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨π, ?_, fun x hx ↦ ?_⟩
  · have hproj1 : U.projectionOnto V hUV 1 = v₀ := U.projectionOnto_apply_of_mem_left hUV h1U
    have hW1 : projW v₀ = 0 := Submodule.projectionOnto_apply_of_mem_right hLW.symm
      (LinearMap.mem_range.mpr ⟨1, by simp [t]⟩)
    have hc1 : coord₀ v₀ = 1 := by
      simpa [t] using LinearMap.linearProjOfIsCompl_apply_left (q := W) t ht_inj hLW 1
    simp only [π, LinearMap.coe_comp, Function.comp_apply, hproj1, f, LinearMap.add_apply,
      hc1, hW1, map_zero, add_zero]
  · let xs : {z // z ∈ s} := ⟨x, hx⟩
    have hprojx : U.projectionOnto V hUV x = uOf xs :=
      U.projectionOnto_apply_of_mem_left hUV (uOf xs).2
    have hle_δ : δ ≤ x / denom xs := by
      have hne : s.Nonempty := ⟨x, hx⟩
      calc δ = s.attach.inf' hne.attach (fun z ↦ z.1 / denom z) := by dsimp only [δ]; split_ifs; rfl
        _ ≤ xs.1 / denom xs := Finset.inf'_le _ (Finset.mem_attach s xs)
    have hdiff : |x - (f (uOf xs) : ℝ)| < x :=
      calc |x - (f (uOf xs) : ℝ)|
          = |∑ j : Fin m, (b.repr (projW (uOf xs)) j : ℝ) *
              (((b j : W) : U).1 - (y j : ℝ))| := congrArg abs (hf_val (uOf xs))
        _ ≤ ∑ j : Fin m, |(b.repr (projW (uOf xs)) j : ℝ)| *
              |((b j : W) : U).1 - (y j : ℝ)| := (Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
        _ ≤ (∑ j : Fin m, |(b.repr (projW (uOf xs)) j : ℝ)|) * δ := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy j).le (abs_nonneg _)
        _ < denom xs * δ := mul_lt_mul_of_pos_right (by dsimp only [denom]; linarith) hδ_pos
        _ ≤ denom xs * (x / denom xs) := mul_le_mul_of_nonneg_left hle_δ (hdenom_pos xs).le
        _ = x := mul_div_cancel₀ _ (hdenom_pos xs).ne'
    have hpos_real : (0 : ℝ) < (f (uOf xs) : ℝ) := by linarith [(abs_sub_lt_iff.mp hdiff).1]
    simpa only [π, LinearMap.coe_comp, Function.comp_apply, hprojx] using Rat.cast_pos.mp hpos_real

private lemma exists_ratLinearMap_one_and_nonneg (s : Finset ℝ) (hs : ∀ x ∈ s, 0 ≤ x) :
    ∃ π : ℝ →ₗ[ℚ] ℚ, π 1 = 1 ∧ ∀ x ∈ s, 0 ≤ π x := by
  classical
  obtain ⟨π, hπ1, hpos⟩ := exists_ratLinearMap_one_and_pos (s.filter (0 < ·))
    (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
  refine ⟨π, hπ1, fun x hx ↦ ?_⟩; rcases eq_or_lt_of_le (hs x hx) with rfl | hxp
  · simp
  · exact (hpos x (Finset.mem_filter.mpr ⟨hx, hxp⟩)).le

private noncomputable def retractRealPicard (π : ℝ →ₗ[ℚ] ℚ) :
    (ℝ ⊗[ℤ] Additive (LineBundleClass X)) →ₗ[ℚ] (ℚ ⊗[ℤ] Additive (LineBundleClass X)) where
  toFun := TensorProduct.map (π.restrictScalars ℤ) LinearMap.id
  map_add' := map_add _
  map_smul' q x := by
    induction x using TensorProduct.inductionOn with
    | tmul r g =>
      simp only [RingHom.id_apply, TensorProduct.smul_tmul', TensorProduct.map_tmul,
        LinearMap.restrictScalars_apply, LinearMap.id_coe, id_eq]
      change (π (q • r)) ⊗ₜ[ℤ] g = q • (π r ⊗ₜ[ℤ] g); rw [map_smul, TensorProduct.smul_tmul']
    | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]

private lemma retractRealPicard_toRealPicard {π : ℝ →ₗ[ℚ] ℚ} (hπ : π 1 = 1)
    (ζ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) : retractRealPicard π (toRealPicard ζ) = ζ := by
  induction ζ using TensorProduct.inductionOn with
  | tmul q g =>
    change (π (q : ℝ)) ⊗ₜ[ℤ] g = q ⊗ₜ[ℤ] g
    rw [show (q : ℝ) = q • (1 : ℝ) by rw [Rat.smul_def, mul_one], map_smul, hπ,
      smul_eq_mul, mul_one]
  | add u v ihu ihv => rw [map_add, map_add, ihu, ihv]

private lemma retractRealPicard_smul_tmul (π : ℝ →ₗ[ℚ] ℚ) (r : ℝ) (S : LineBundleClass X) :
    retractRealPicard π (r • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul S)) =
      π r • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul S) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  change π r ⊗ₜ[ℤ] Additive.ofMul S = _; rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private lemma toRealPicard_rat_smul_tmul (q : ℚ) (L : LineBundleClass X) :
    toRealPicard (q • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul L)) =
      (q : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul L) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, toRealPicard_tmul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- `LineBundleClass.toRealPicard` is injective. -/
theorem toRealPicard_injective : Function.Injective (toRealPicard (X := X)) := by
  obtain ⟨π, hπ, -⟩ := exists_ratLinearMap_one_and_pos ∅ (fun _ hx ↦ False.elim (by simp at hx))
  exact Function.LeftInverse.injective (retractRealPicard_toRealPicard (X := X) hπ)

private def IsQSemiampleCone (η : ℚ ⊗[ℤ] Additive (LineBundleClass X)) : Prop :=
  ∀ ζ : ℚ ⊗[ℤ] Additive (LineBundleClass X), qStableBaseLocus (ζ + η) ⊆ qStableBaseLocus ζ

private lemma isQSemiampleCone_zero :
    IsQSemiampleCone (0 : ℚ ⊗[ℤ] Additive (LineBundleClass X)) := fun ζ ↦ by simp

private lemma IsQSemiampleCone.add {η₁ η₂ : ℚ ⊗[ℤ] Additive (LineBundleClass X)}
    (h₁ : IsQSemiampleCone η₁) (h₂ : IsQSemiampleCone η₂) : IsQSemiampleCone (η₁ + η₂) :=
  fun ζ ↦ by rw [← add_assoc]; exact (h₂ _).trans (h₁ _)

private lemma isQSemiampleCone_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℚ ⊗[ℤ] Additive (LineBundleClass X)} (hf : ∀ i ∈ s, IsQSemiampleCone (f i)) :
    IsQSemiampleCone (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isQSemiampleCone_zero
  | @insert i s his ih =>
    rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma IsSemiample.isQSemiampleCone_smul {S : LineBundleClass X} (hS : S.IsSemiample)
    {q : ℚ} (hq : 0 ≤ q) : IsQSemiampleCone (q • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul S)) := by
  intro ζ x hx; rcases eq_or_lt_of_le hq with rfl | hpos
  · simpa only [zero_smul, add_zero] using hx
  · exact (qStableBaseLocus_add_subset _ _ hx).elim id fun h ↦ False.elim (by
      rwa [qStableBaseLocus_smul_of_pos hpos, hS.qStableBaseLocus_tmul_eq_empty] at h)

private lemma IsQSemiampleCone.subset_of_sub {ζ₁ ζ₂ : ℚ ⊗[ℤ] Additive (LineBundleClass X)}
    (h : IsQSemiampleCone (ζ₁ - ζ₂)) : qStableBaseLocus ζ₁ ⊆ qStableBaseLocus ζ₂ := by
  simpa only [add_sub_cancel] using h ζ₂

private lemma exists_pos_pow_mul_inv_isSemiample_picard (B : LineBundleClass X)
    {A : LineBundleClass X} (hA : A.IsAmple) : ∃ N : ℕ, 0 < N ∧ (A ^ N * B⁻¹).IsSemiample := by
  obtain ⟨F, hF⟩ := mk_surjective B⁻¹
  obtain ⟨N, hN, hgen⟩ := hA.exists_forall_ge_isGloballyGenerated F
  refine ⟨N, hN, isSemiample_iff_exists_isGloballyGenerated.mpr ⟨1, Nat.one_pos, fun E hE ↦ ?_⟩⟩
  rw [pow_one, ← hF] at hE; exact (hgen N le_rfl E hE).1

private lemma tmul_real_pow_mul_inv_eq (A B : LineBundleClass X) (N : ℕ) :
    (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (A ^ N * B⁻¹) =
      (N : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul A) - (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul B := by
  rw [ofMul_mul, ofMul_pow, ofMul_inv, TensorProduct.tmul_add, TensorProduct.tmul_neg,
    TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul ℝ, sub_eq_add_neg]

/-- On any scheme $X$, Birkar's real augmented base locus agrees with `augmentedBaseLocus` on
rational Picard classes: $\mathbf{B}_+(\mathrm{toRealPicard}(\zeta)) = \mathbf{B}_+(\zeta)$. -/
theorem rAugmentedBaseLocus_toRealPicard (ζ₀ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    rAugmentedBaseLocus (toRealPicard ζ₀) = augmentedBaseLocus ζ₀ := by
  classical
  refine Set.Subset.antisymm (fun x hx ↦ mem_augmentedBaseLocus_iff.mpr fun A hA ↦
      mem_augmentedBaseLocusWith_iff.mpr fun ε hε ↦ mem_rAugmentedBaseLocus_iff.mp hx _ _
        (hA.isRAmple_smul_tmul (Rat.cast_pos.mpr hε))
        (by rw [map_sub, toRealPicard_rat_smul_tmul, sub_add_cancel]))
    fun x hx ↦ mem_rAugmentedBaseLocus_iff.mpr fun ζ α hα hξ ↦ ?_
  obtain ⟨n, hn, r, A, hr, hA, rfl⟩ := hα; let j₀ : Fin n := ⟨0, hn⟩; let A₀ := A j₀
  choose M hM_pos hM_semi using fun j : Fin n ↦ exists_pos_pow_mul_inv_isSemiample_picard A₀ (hA j)
  obtain ⟨π, hπ1, hπpos⟩ := exists_ratLinearMap_one_and_pos (Finset.univ.image r)
    (fun _ hy ↦ by obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy; exact hr j)
  have hπr (j : Fin n) : 0 < π (r j) := hπpos (r j) (Finset.mem_image_of_mem r (Finset.mem_univ j))
  have hrat : ζ₀ - ζ = ∑ j : Fin n, π (r j) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (A j)) := by
    have hmap := congrArg (retractRealPicard π) (show toRealPicard (ζ₀ - ζ) =
      ∑ j : Fin n, r j • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (A j)) by rw [map_sub, hξ]; abel)
    rwa [retractRealPicard_toRealPicard hπ1, map_sum,
      Finset.sum_congr rfl fun j _ ↦ retractRealPicard_smul_tmul π (r j) (A j)] at hmap
  let ε : ℚ := ∑ j : Fin n, π (r j) / (M j : ℚ)
  have hε_pos : 0 < ε := Finset.sum_pos
    (fun j _ ↦ div_pos (hπr j) (Nat.cast_pos.mpr (hM_pos j))) ⟨j₀, Finset.mem_univ j₀⟩
  have hsub_q : (ζ₀ - ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A₀)) - ζ =
      ∑ j : Fin n, (π (r j) / (M j : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul ((A j) ^ M j * A₀⁻¹)) := by
    have hterm (j : Fin n) :
        (π (r j) / (M j : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul ((A j) ^ M j * A₀⁻¹)) =
        π (r j) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (A j)) -
          (π (r j) / (M j : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A₀) := by
      rw [ofMul_mul, ofMul_pow, ofMul_inv, TensorProduct.tmul_add, TensorProduct.tmul_neg,
        TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul ℚ, ← sub_eq_add_neg, smul_sub,
        smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (hM_pos j).ne')]
    simp_rw [hterm, Finset.sum_sub_distrib, ← hrat, ← Finset.sum_smul]
    change ζ₀ - ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A₀) - ζ =
      (ζ₀ - ζ) - ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A₀); abel
  have hcone : IsQSemiampleCone ((ζ₀ - ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A₀)) - ζ) := by
    rw [hsub_q]; exact isQSemiampleCone_sum Finset.univ fun j _ ↦
      (hM_semi j).isQSemiampleCone_smul (div_nonneg (hπr j).le (Nat.cast_nonneg _))
  exact hcone.subset_of_sub
    (mem_augmentedBaseLocusWith_iff.mp (mem_augmentedBaseLocus_iff.mp hx A₀ (hA j₀)) ε hε_pos)

/-- Variant of `exists_sum_smul_isAmple` along $f : Y \to X$ carrying an ample class $A$ on $X$ to
an ample class $f^* A$ on $Y$: every $\xi \in \mathbb{R} \otimes_{\mathbb{Z}} \mathrm{Pic}(X)$ is a
finite $\mathbb{R}$-linear combination of classes $B_i$ with both $B_i$ and $f^* B_i$ ample. -/
theorem exists_sum_smul_isAmple_pullback (f : Y ⟶ X) {A : LineBundleClass X} (hA : A.IsAmple)
    (hAf : (pullback f A).IsAmple) (ξ : ℝ ⊗[ℤ] Additive (LineBundleClass X)) :
    ∃ (n : ℕ) (t : Fin n → ℝ) (B : Fin n → LineBundleClass X),
      (∀ i, (B i).IsAmple ∧ (pullback f (B i)).IsAmple) ∧
        ξ = ∑ i : Fin n, t i • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (B i)) := by
  induction ξ using TensorProduct.inductionOn with
  | tmul r g =>
    obtain ⟨b, rfl⟩ := Additive.ofMul.surjective g; obtain ⟨F, hF⟩ := mk_surjective b
    obtain ⟨N, _, hgen⟩ := hA.exists_forall_ge_isGloballyGenerated F
    obtain ⟨E, hE⟩ := mk_surjective (A ^ N * b)
    have hEgen : E.IsGloballyGenerated := (hgen N le_rfl E (by rw [hF, hE])).1
    have hEpb : ((InvertibleSheaf.pullback f).obj E).IsGloballyGenerated := by
      rw [← InvertibleSheaf.baseLocus_eq_empty_iff, ← baseLocus_mk, ← pullback_mk]
      exact Set.subset_empty_iff.mp ((baseLocus_pullback_subset f (mk E)).trans
        (by rw [baseLocus_mk, InvertibleSheaf.baseLocus_eq_empty_iff.mpr hEgen]; rfl))
    let B₁ : LineBundleClass X := A * mk E; let B₂ : LineBundleClass X := A ^ (N + 1)
    have hB₁f : (pullback f B₁).IsAmple := by
      rw [show pullback f B₁ = pullback f A * mk ((InvertibleSheaf.pullback f).obj E) by
        rw [← pullbackHom_apply, map_mul, pullbackHom_apply, pullbackHom_apply, pullback_mk]]
      exact hAf.mul_of_isGloballyGenerated hEpb
    have hB₂f : (pullback f B₂).IsAmple := by
      rw [show pullback f B₂ = (pullback f A) ^ (N + 1) by
        rw [← pullbackHom_apply, map_pow, pullbackHom_apply]]
      exact hAf.pow (Nat.succ_pos N)
    have hb : b = B₁ * B₂⁻¹ := by
      dsimp only [B₁, B₂]; rw [hE, pow_succ', ← mul_assoc A, mul_comm (A * A ^ N) b,
        mul_inv_cancel_right]
    refine ⟨2, ![r, -r], ![B₁, B₂], fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact ⟨hA.mul_of_isGloballyGenerated hEgen, hB₁f⟩
      · exact ⟨hA.pow (Nat.succ_pos N), hB₂f⟩
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one, hb, ofMul_mul, ofMul_inv,
        TensorProduct.tmul_add, TensorProduct.tmul_neg, ← TensorProduct.neg_tmul]
  | add u v ihu ihv =>
    obtain ⟨n₁, t₁, B₁, hB₁, hu⟩ := ihu; obtain ⟨n₂, t₂, B₂, hB₂, hv⟩ := ihv
    refine ⟨n₁ + n₂, Fin.append t₁ t₂, Fin.append B₁ B₂,
      fin_append_prop (P := fun L ↦ L.IsAmple ∧ (pullback f L).IsAmple) hB₁ hB₂, ?_⟩
    rw [hu, hv, Fin.sum_univ_add]; congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;> simp

/-- Any real Picard class $\xi \in \mathbb{R} \otimes_{\mathbb{Z}} \mathrm{Pic}(X)$ on a scheme
carrying an ample class $A$ admits a finite representation $\xi = \sum_{i=1}^n t_i (1 \otimes B_i)$
with each $B_i$ ample. -/
theorem exists_sum_smul_isAmple {A : LineBundleClass X} (hA : A.IsAmple)
    (ξ : ℝ ⊗[ℤ] Additive (LineBundleClass X)) :
    ∃ (n : ℕ) (t : Fin n → ℝ) (B : Fin n → LineBundleClass X),
      (∀ i, (B i).IsAmple) ∧ ξ = ∑ i : Fin n, t i • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (B i)) :=
  let ⟨n, t, B, hB, hξ⟩ :=
    exists_sum_smul_isAmple_pullback (𝟙 X) hA (by simpa only [pullback_id] using hA) ξ
  ⟨n, t, B, fun i ↦ (hB i).1, hξ⟩

/-- **Birkar's floor-rounding characterization of the real augmented base locus**: given any ample
class $A$ and any finite representation $\xi = \sum_{i \in I} t_i (1 \otimes B_i)$ with $B_i$ ample,
$$\mathbf{B}_+(\xi) = \bigcap_{m > 0} \mathbf{B}\!\left(\sum_{i \in I}
\frac{\lfloor m t_i \rfloor}{m} (1 \otimes B_i) - \frac{1}{m} (1 \otimes A)\right).$$ -/
theorem rAugmentedBaseLocus_eq_iInter_floor {ι : Type*} (I : Finset ι) {A : LineBundleClass X}
    (hA : A.IsAmple) (t : ι → ℝ) (B : ι → LineBundleClass X) (hB : ∀ i ∈ I, (B i).IsAmple)
    (ξ : ℝ ⊗[ℤ] Additive (LineBundleClass X))
    (hξ : ξ = ∑ i ∈ I, t i • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (B i))) :
    rAugmentedBaseLocus ξ = ⋂ (m : ℕ) (_ : 0 < m), qStableBaseLocus
      (∑ i ∈ I, ((⌊(m : ℝ) * t i⌋ : ℚ) / (m : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (B i)) -
        (1 / (m : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)) := by
  classical
  let roundClass (m : ℕ) : ℚ ⊗[ℤ] Additive (LineBundleClass X) :=
    ∑ i ∈ I, ((⌊(m : ℝ) * t i⌋ : ℚ) / (m : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (B i)) -
      (1 / (m : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)
  let remReal (m : ℕ) : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
    (1 / (m : ℝ)) • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul A) +
      ∑ i ∈ I, (t i - (⌊(m : ℝ) * t i⌋ : ℝ) / (m : ℝ)) • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (B i))
  have hsplit (m : ℕ) : ξ = toRealPicard (roundClass m) + remReal m := by
    have hto : toRealPicard (roundClass m) =
        ∑ i ∈ I, ((⌊(m : ℝ) * t i⌋ : ℝ) / (m : ℝ)) • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (B i)) -
          (1 / (m : ℝ)) • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul A) := by
      dsimp only [roundClass]; rw [map_sub, map_sum, toRealPicard_rat_smul_tmul]
      simp only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [toRealPicard_rat_smul_tmul, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    rw [hto, hξ]; dsimp only [remReal]
    rw [show ∑ i ∈ I, t i • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (B i)) =
        ∑ i ∈ I, ((⌊(m : ℝ) * t i⌋ : ℝ) / (m : ℝ)) • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (B i)) +
          ∑ i ∈ I, (t i - (⌊(m : ℝ) * t i⌋ : ℝ) / (m : ℝ)) •
            ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (B i)) by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← add_smul, add_sub_cancel]]; abel
  have hrem_ample (m : ℕ) (hm : 0 < m) : IsRAmple (remReal m) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hadd : ∀ T : Finset ι, (∀ i ∈ T, (B i).IsAmple) →
        IsRAmple ((1 / (m : ℝ)) • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul A) +
          ∑ i ∈ T, (t i - (⌊(m : ℝ) * t i⌋ : ℝ) / (m : ℝ)) •
            ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (B i))) := by
      intro T; induction T using Finset.induction_on with
      | empty => intro _; simpa only [Finset.sum_empty, add_zero] using
          hA.isRAmple_smul_tmul (one_div_pos.mpr hm_pos)
      | @insert i T hiT ih =>
        intro hT; rw [Finset.sum_insert hiT, add_comm ((t i - _) • _), ← add_assoc]
        exact (ih fun j hj ↦ hT j (Finset.mem_insert_of_mem hj)).add_smul_of_nonneg
          (sub_nonneg.mpr ((div_le_iff₀ hm_pos).mpr (by linarith [Int.floor_le ((m : ℝ) * t i)])))
          (hT i (Finset.mem_insert_self i T))
    exact hadd I hB
  refine Set.Subset.antisymm (Set.subset_iInter₂ fun m hm x hx ↦
    mem_rAugmentedBaseLocus_iff.mp hx (roundClass m) (remReal m) (hrem_ample m hm) (hsplit m))
    fun x hx ↦ mem_rAugmentedBaseLocus_iff.mpr fun ζ α hα hξα ↦ ?_
  obtain ⟨n, hn, r, C, hr, hC, rfl⟩ := hα; let j₀ : Fin n := ⟨0, hn⟩; let C₀ := C j₀
  obtain ⟨NA, _, hNA_semi⟩ := exists_pos_pow_mul_inv_isSemiample_picard A (hC j₀)
  choose NB _ hNB_semi using fun i : ι ↦ exists_pos_pow_mul_inv_isSemiample_picard (B i) (hC j₀)
  let tot : ℝ := (NA : ℝ) + ∑ i ∈ I, (NB i : ℝ); obtain ⟨m, hm_gt⟩ := exists_nat_gt (tot / r j₀)
  have htot_nonneg : 0 ≤ tot :=
    add_nonneg (Nat.cast_nonneg NA) (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg (NB i))
  have hm_pos_real : (0 : ℝ) < (m : ℝ) := lt_of_le_of_lt (div_nonneg htot_nonneg (hr j₀).le) hm_gt
  have hm_pos : 0 < m := Nat.cast_pos.mp hm_pos_real
  have hbound : tot / (m : ℝ) < r j₀ :=
    (div_lt_iff₀ hm_pos_real).mpr (by linarith [(div_lt_iff₀ (hr j₀)).mp hm_gt])
  let dA : ℝ := 1 / (m : ℝ); let dB (i : ι) : ℝ := t i - (⌊(m : ℝ) * t i⌋ : ℝ) / (m : ℝ)
  have hdB_nonneg (i : ι) : 0 ≤ dB i :=
    sub_nonneg.mpr ((div_le_iff₀ hm_pos_real).mpr (by linarith [Int.floor_le ((m : ℝ) * t i)]))
  have hdB_lt (i : ι) : dB i < 1 / (m : ℝ) := (lt_div_iff₀ hm_pos_real).mpr (by
    dsimp only [dB]; rw [sub_mul, div_mul_cancel₀ _ hm_pos_real.ne']
    linarith [Int.lt_floor_add_one ((m : ℝ) * t i)])
  let c₀ : ℝ := r j₀ - dA * (NA : ℝ) - ∑ i ∈ I, dB i * (NB i : ℝ)
  have hc₀_pos : 0 < c₀ := by
    have hle : dA * (NA : ℝ) + ∑ i ∈ I, dB i * (NB i : ℝ) ≤ tot / (m : ℝ) :=
      calc dA * (NA : ℝ) + ∑ i ∈ I, dB i * (NB i : ℝ)
          ≤ (1 / (m : ℝ)) * (NA : ℝ) + ∑ i ∈ I, (1 / (m : ℝ)) * (NB i : ℝ) :=
            add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (hdB_lt i).le (Nat.cast_nonneg _))
        _ = tot / (m : ℝ) := by rw [← Finset.mul_sum]; dsimp only [tot]; ring
    dsimp only [c₀]; linarith
  let cFin (j : Fin n) : ℝ := if j = j₀ then c₀ else r j
  have hcFin_pos (j : Fin n) : 0 < cFin j := by dsimp only [cFin]; split_ifs; exacts [hc₀_pos, hr j]
  let Scoef : Finset ℝ := insert dA (Finset.univ.image cFin ∪ I.image dB)
  have hScoef_nonneg : ∀ y ∈ Scoef, 0 ≤ y := fun y hy ↦ by
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (one_div_pos.mpr hm_pos_real).le
    · rcases Finset.mem_union.mp hy with hy1 | hy2
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy1; exact (hcFin_pos j).le
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy2; exact hdB_nonneg i
  obtain ⟨π, hπ1, hπ_nonneg⟩ := exists_ratLinearMap_one_and_nonneg Scoef hScoef_nonneg
  have hreal_eq : toRealPicard (roundClass m - ζ) =
      (∑ j : Fin n, cFin j • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (C j))) +
        dA • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (C₀ ^ NA * A⁻¹)) +
        ∑ i ∈ I, dB i • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (C₀ ^ NB i * (B i)⁻¹)) := by
    rw [show toRealPicard (roundClass m - ζ) =
        (∑ j : Fin n, r j • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (C j))) - remReal m by
      rw [map_sub, ← sub_eq_of_eq_add (hsplit m), hξα]; abel]
    have hsum_cFin : (∑ j : Fin n, cFin j • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (C j))) =
        (∑ j : Fin n, r j • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (C j))) -
          (dA * (NA : ℝ) + ∑ i ∈ I, dB i * (NB i : ℝ)) •
            ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul C₀) := by
      have htail : (∑ j ∈ Finset.univ.erase j₀, cFin j • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (C j))) =
          ∑ j ∈ Finset.univ.erase j₀, r j • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (C j)) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1; simp [cFin, hne]
      have hhead : cFin j₀ = c₀ := by simp [cFin]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase (Finset.univ : Finset (Fin n))
          (fun j ↦ r j • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (C j))) (Finset.mem_univ j₀), htail, hhead]
      dsimp only [c₀, C₀]; simp only [sub_smul, add_smul]; abel
    rw [hsum_cFin, show dA • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (C₀ ^ NA * A⁻¹)) =
        (dA * (NA : ℝ)) • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul C₀) -
          dA • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul A) by
        rw [tmul_real_pow_mul_inv_eq, smul_sub, smul_smul],
      show ∑ i ∈ I, dB i • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (C₀ ^ NB i * (B i)⁻¹)) =
        (∑ i ∈ I, dB i * (NB i : ℝ)) • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul C₀) -
          ∑ i ∈ I, dB i • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (B i)) by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [tmul_real_pow_mul_inv_eq, smul_sub, smul_smul]]
    dsimp only [remReal, dA, dB]; rw [add_smul]; abel
  have hrat_eq : roundClass m - ζ =
      (∑ j : Fin n, π (cFin j) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (C j))) +
        π dA • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (C₀ ^ NA * A⁻¹)) +
        ∑ i ∈ I, π (dB i) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (C₀ ^ NB i * (B i)⁻¹)) := by
    have hmap := congrArg (retractRealPicard π) hreal_eq
    rwa [retractRealPicard_toRealPicard hπ1, map_add, map_add, map_sum, map_sum,
      retractRealPicard_smul_tmul,
      Finset.sum_congr rfl fun j _ ↦ retractRealPicard_smul_tmul π (cFin j) (C j),
      Finset.sum_congr rfl fun i _ ↦ retractRealPicard_smul_tmul π (dB i) _] at hmap
  have hcone : IsQSemiampleCone (roundClass m - ζ) := by
    rw [hrat_eq]
    refine ((isQSemiampleCone_sum Finset.univ fun j _ ↦
        (hC j).isSemiample.isQSemiampleCone_smul (hπ_nonneg (cFin j)
          (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image_of_mem cFin (Finset.mem_univ j)))))).add
      (hNA_semi.isQSemiampleCone_smul (hπ_nonneg dA (Finset.mem_insert_self dA _)))).add
      (isQSemiampleCone_sum I fun i hi ↦ (hNB_semi i).isQSemiampleCone_smul
        (hπ_nonneg (dB i) (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem dB hi)))))
  exact hcone.subset_of_sub (Set.mem_iInter₂.mp hx m hm_pos)

/-! ### Part 4: Cartier / Real-Cartier Bridge and Finite-Pullback Reduction -/

/-- Pullback equality for integral stable base loci implies pullback equality for rational stable
base loci on all $\zeta \in \mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Pic}(Y)$. -/
theorem qStableBaseLocus_qPullback_eq_of_forall (f : X ⟶ Y)
    (hstab : ∀ a : LineBundleClass Y, (pullback f a).stableBaseLocus = f ⁻¹' a.stableBaseLocus)
    (ζ : ℚ ⊗[ℤ] Additive (LineBundleClass Y)) :
    qStableBaseLocus (qPullback f ζ) = f ⁻¹' qStableBaseLocus ζ := by
  obtain ⟨m, hm, a, ha⟩ := exists_pos_nsmul_eq_tmul_one ζ
  have hpb : m • qPullback f ζ = (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (pullback f a) := by
    rw [← map_nsmul, ha, qPullback_tmul]
  rw [qStableBaseLocus_eq_of_nsmul_eq hm hpb, qStableBaseLocus_eq_of_nsmul_eq hm ha, hstab a]

/-- **Reduction theorem for the real augmented base locus**: if $f : X \to Y$ pulls back an ample
class $A$ on $Y$ to an ample class $f^* A$ on $X$, and $\mathbf{B}(f^* a) = f^{-1}(\mathbf{B}(a))$
for all $a \in \mathrm{Pic}(Y)$, then $\mathbf{B}_+(f^* \xi) = f^{-1}(\mathbf{B}_+(\xi))$ for all
$\xi \in \mathbb{R} \otimes_{\mathbb{Z}} \mathrm{Pic}(Y)$. -/
theorem rAugmentedBaseLocus_rPullback_eq (f : X ⟶ Y) {A : LineBundleClass Y} (hA : A.IsAmple)
    (hAf : (pullback f A).IsAmple)
    (hstab : ∀ a : LineBundleClass Y, (pullback f a).stableBaseLocus = f ⁻¹' a.stableBaseLocus)
    (ξ : ℝ ⊗[ℤ] Additive (LineBundleClass Y)) :
    rAugmentedBaseLocus (rPullback f ξ) = f ⁻¹' rAugmentedBaseLocus ξ := by
  obtain ⟨n, t, B, hB, rfl⟩ := exists_sum_smul_isAmple_pullback f hA hAf ξ
  have hpb_sum : rPullback f (∑ i : Fin n, t i • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (B i))) =
      ∑ i : Fin n, t i • ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (pullback f (B i))) := by
    simp only [map_sum, map_smul, rPullback_tmul]
  rw [rAugmentedBaseLocus_eq_iInter_floor Finset.univ hA t B (fun i _ ↦ (hB i).1) _ rfl,
    rAugmentedBaseLocus_eq_iInter_floor Finset.univ hAf t (fun i ↦ pullback f (B i))
      (fun i _ ↦ (hB i).2) _ hpb_sum, Set.preimage_iInter₂]
  refine Set.iInter₂_congr fun m _ ↦ ?_
  rw [show (∑ i : Fin n, ((⌊(m : ℝ) * t i⌋ : ℚ) / (m : ℚ)) •
        ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (pullback f (B i))) -
      (1 / (m : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (pullback f A))) =
      qPullback f (∑ i : Fin n, ((⌊(m : ℝ) * t i⌋ : ℚ) / (m : ℚ)) •
          ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (B i)) -
        (1 / (m : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)) by
    simp only [map_sub, map_sum, map_smul, qPullback_tmul]]
  exact qStableBaseLocus_qPullback_eq_of_forall f hstab _

/-- **Finite-morphism reduction theorem for the real augmented base locus**: if $f : X \to Y$ is
finite, $Y$ carries an ample class, and $\mathbf{B}(f^* a) = f^{-1}(\mathbf{B}(a))$ for all
$a \in \mathrm{Pic}(Y)$, then $\mathbf{B}_+(f^* \xi) = f^{-1}(\mathbf{B}_+(\xi))$ for all
$\xi \in \mathbb{R} \otimes_{\mathbb{Z}} \mathrm{Pic}(Y)$. -/
theorem rAugmentedBaseLocus_rPullback_eq_of_isFinite (f : X ⟶ Y) [IsFinite f]
    (hAmp : ∃ A : LineBundleClass Y, A.IsAmple)
    (hstab : ∀ a : LineBundleClass Y, (pullback f a).stableBaseLocus = f ⁻¹' a.stableBaseLocus)
    (ξ : ℝ ⊗[ℤ] Additive (LineBundleClass Y)) :
    rAugmentedBaseLocus (rPullback f ξ) = f ⁻¹' rAugmentedBaseLocus ξ :=
  let ⟨_, hA⟩ := hAmp; rAugmentedBaseLocus_rPullback_eq f hA (hA.pullback_of_isFinite f) hstab ξ

end LineBundleClass

namespace Scheme

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

namespace RatCartierDivisor

/-- Canonical $\mathbb{Q}$-linear map from $\mathbb{Q}$-Cartier divisors to rational Picard
classes. -/
noncomputable def toQPicard :
    RatCartierDivisor X →ₗ[ℚ] (ℚ ⊗[ℤ] Additive (LineBundleClass X)) :=
  LinearMap.baseChange ℚ CartierDivisor.toLineBundleClassHom.toIntLinearMap

/-- Definitional unfolding of `Scheme.RatCartierDivisor.toQPicard`. -/
theorem toQPicard_def : (toQPicard (X := X)) =
    LinearMap.baseChange ℚ CartierDivisor.toLineBundleClassHom.toIntLinearMap := by rfl

/-- Evaluation of `Scheme.RatCartierDivisor.toQPicard` on a pure tensor $q \otimes D$. -/
@[simp, grind =]
theorem toQPicard_tmul (q : ℚ) (D : CartierDivisor X) :
    toQPicard (q ⊗ₜ[ℤ] D) = q ⊗ₜ[ℤ] Additive.ofMul D.toLineBundleClass := by
  rw [toQPicard_def, LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
    CartierDivisor.toLineBundleClassHom_apply]

/-- Dominant pullback of $\mathbb{Q}$-Cartier divisors commutes with `toQPicard`. -/
@[simp, grind =]
theorem toQPicard_pullback (f : X ⟶ Y) [IsDominant f] (D : RatCartierDivisor Y) :
    (pullback f D).toQPicard =
      PaperLib.AlgebraicGeometry.LineBundleClass.qPullback f D.toQPicard := by
  induction D using TensorProduct.inductionOn with
  | tmul q E =>
    rw [pullback_tmul, toQPicard_tmul, toQPicard_tmul,
      PaperLib.AlgebraicGeometry.LineBundleClass.qPullback_tmul,
      CartierDivisor.toLineBundleClass_pullback]
  | add u v ihu ihv => rw [map_add, map_add, ihu, ihv, map_add, map_add]

end RatCartierDivisor

namespace RealCartierDivisor

/-- Canonical $\mathbb{R}$-linear map from $\mathbb{R}$-Cartier divisors to real Picard classes. -/
noncomputable def toRealPicard :
    RealCartierDivisor X →ₗ[ℝ] (ℝ ⊗[ℤ] Additive (LineBundleClass X)) :=
  LinearMap.baseChange ℝ CartierDivisor.toLineBundleClassHom.toIntLinearMap

/-- Definitional unfolding of `Scheme.RealCartierDivisor.toRealPicard`. -/
theorem toRealPicard_def : (toRealPicard (X := X)) =
    LinearMap.baseChange ℝ CartierDivisor.toLineBundleClassHom.toIntLinearMap := by rfl

/-- Evaluation of `Scheme.RealCartierDivisor.toRealPicard` on a pure tensor $r \otimes D$. -/
@[simp, grind =]
theorem toRealPicard_tmul (r : ℝ) (D : CartierDivisor X) :
    toRealPicard (r ⊗ₜ[ℤ] D) = r ⊗ₜ[ℤ] Additive.ofMul D.toLineBundleClass := by
  rw [toRealPicard_def, LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
    CartierDivisor.toLineBundleClassHom_apply]

/-- Compatibility of `toRealPicard` with `RatCartierDivisor.toRealCartierDivisor` and
`LineBundleClass.toRealPicard`. -/
@[simp, grind =]
theorem toRealPicard_toRealCartierDivisor (D : RatCartierDivisor X) :
    D.toRealCartierDivisor.toRealPicard = LineBundleClass.toRealPicard D.toQPicard := by
  induction D using TensorProduct.inductionOn with
  | tmul q E =>
    rw [RatCartierDivisor.toRealCartierDivisor_tmul, toRealPicard_tmul,
      RatCartierDivisor.toQPicard_tmul, LineBundleClass.toRealPicard_tmul]
  | add u v ihu ihv => rw [map_add, map_add, ihu, ihv, map_add, map_add]

/-- Dominant pullback of $\mathbb{R}$-Cartier divisors commutes with `toRealPicard`. -/
@[simp, grind =]
theorem toRealPicard_pullback (f : X ⟶ Y) [IsDominant f] (D : RealCartierDivisor Y) :
    (pullback f D).toRealPicard = LineBundleClass.rPullback f D.toRealPicard := by
  induction D using TensorProduct.inductionOn with
  | tmul r E =>
    rw [pullback_tmul, toRealPicard_tmul, toRealPicard_tmul, LineBundleClass.rPullback_tmul,
      CartierDivisor.toLineBundleClass_pullback]
  | add u v ihu ihv => rw [map_add, map_add, ihu, ihv, map_add, map_add]

/-- **Finite-morphism reduction theorem for $\mathbb{R}$-Cartier divisors**: if $f : X \to Y$ is a
dominant finite morphism between integral schemes, $Y$ carries an ample line-bundle class, and
$\mathbf{B}(f^* a) = f^{-1}(\mathbf{B}(a))$ for all $a \in \mathrm{Pic}(Y)$, then
$\mathbf{B}_+(f^* D) = f^{-1}(\mathbf{B}_+(D))$ for every $\mathbb{R}$-Cartier divisor $D$. -/
theorem rAugmentedBaseLocus_pullback_eq_of_isFinite (f : X ⟶ Y) [IsDominant f] [IsFinite f]
    (hAmp : ∃ A : LineBundleClass Y, A.IsAmple)
    (hstab : ∀ a : LineBundleClass Y,
      (LineBundleClass.pullback f a).stableBaseLocus = f ⁻¹' a.stableBaseLocus)
    (D : RealCartierDivisor Y) :
    LineBundleClass.rAugmentedBaseLocus (pullback f D).toRealPicard =
      f ⁻¹' LineBundleClass.rAugmentedBaseLocus D.toRealPicard := by
  rw [toRealPicard_pullback]
  exact LineBundleClass.rAugmentedBaseLocus_rPullback_eq_of_isFinite f hAmp hstab D.toRealPicard

end RealCartierDivisor

end Scheme

/-! ### Part 5: Domain-Authentic `[Nontrivial]` Witnesses on $\mathbb{P}^1_K$ -/

namespace projectiveLine

variable (K : Type u) [Field K]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)

/-- On $\mathbb{P}^1_K$, $1 \otimes [\mathcal{O}(1)]$ is $\mathbb{R}$-ample. -/
theorem isRAmple_twistingSheaf_one :
    LineBundleClass.IsRAmple ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩ : InvertibleSheaf (projectiveLine K)))) :=
  (isAmple_twistingSheaf_one K).isRAmple_tmul

/-- On $\mathbb{P}^1_K$, $\mathbf{B}_+(1 \otimes [\mathcal{O}(1)]) = \emptyset$. -/
@[simp]
theorem rAugmentedBaseLocus_twistingSheaf_one :
    LineBundleClass.rAugmentedBaseLocus ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩ : InvertibleSheaf (projectiveLine K)))) = ∅ :=
  (isRAmple_twistingSheaf_one K).rAugmentedBaseLocus_eq_empty

/-- On $\mathbb{P}^1_K$, $\mathbf{B}_+(0) = \mathbb{P}^1_K$. -/
@[simp]
theorem rAugmentedBaseLocus_zero :
    LineBundleClass.rAugmentedBaseLocus
      (0 : ℝ ⊗[ℤ] Additive (LineBundleClass (projectiveLine K))) = Set.univ := by
  rw [show (0 : ℝ ⊗[ℤ] Additive (LineBundleClass (projectiveLine K))) =
      LineBundleClass.toRealPicard 0 from (map_zero _).symm,
    LineBundleClass.rAugmentedBaseLocus_toRealPicard, augmentedBaseLocus_zero]

/-- On $\mathbb{P}^1_K$, $0$ is not $\mathbb{R}$-ample. -/
theorem not_isRAmple_zero :
    ¬ LineBundleClass.IsRAmple (0 : ℝ ⊗[ℤ] Additive (LineBundleClass (projectiveLine K))) :=
  fun h ↦ Set.notMem_empty (infinity K)
    (((rAugmentedBaseLocus_zero K).symm.trans h.rAugmentedBaseLocus_eq_empty) ▸
      Set.mem_univ (infinity K))

/-- On $\mathbb{P}^1_K$, $\mathbf{B}_+(1 \otimes [\mathcal{O}(-1)]) = \mathbb{P}^1_K$. -/
@[simp]
theorem rAugmentedBaseLocus_twistingSheaf_neg_one :
    LineBundleClass.rAugmentedBaseLocus ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 (-1), inferInstance⟩ :
        InvertibleSheaf (projectiveLine K)))) = Set.univ := by
  rw [show ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 (-1), inferInstance⟩ : InvertibleSheaf (projectiveLine K)))) =
      LineBundleClass.toRealPicard ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (LineBundleClass.mk
        (⟨Proj.twistingSheaf 𝒜 (-1), inferInstance⟩ : InvertibleSheaf (projectiveLine K)))) by
      simpa only [Rat.cast_one] using (LineBundleClass.toRealPicard_tmul 1 _).symm,
    LineBundleClass.rAugmentedBaseLocus_toRealPicard, augmentedBaseLocus_twistingSheaf_neg_one]

/-- On $\mathbb{P}^1_K$, $1 \otimes [\mathcal{O}(-1)]$ is not $\mathbb{R}$-ample. -/
theorem not_isRAmple_twistingSheaf_neg_one :
    ¬ LineBundleClass.IsRAmple ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 (-1), inferInstance⟩ : InvertibleSheaf (projectiveLine K)))) :=
  fun h ↦ Set.notMem_empty (infinity K)
    (((rAugmentedBaseLocus_twistingSheaf_neg_one K).symm.trans h.rAugmentedBaseLocus_eq_empty) ▸
      Set.mem_univ (infinity K))

/-- Positive non-vacuity witness on $\mathbb{P}^1_{\mathbb{Q}}$. -/
theorem exists_isRAmple_projectiveLine_rat :
    ∃ α : ℝ ⊗[ℤ] Additive (LineBundleClass (projectiveLine ℚ)),
      LineBundleClass.IsRAmple α := ⟨_, isRAmple_twistingSheaf_one ℚ⟩

/-- Negative non-tautology witness on $\mathbb{P}^1_{\mathbb{Q}}$. -/
theorem exists_not_isRAmple_projectiveLine_rat :
    ∃ α : ℝ ⊗[ℤ] Additive (LineBundleClass (projectiveLine ℚ)),
      ¬ LineBundleClass.IsRAmple α := ⟨0, not_isRAmple_zero ℚ⟩

end projectiveLine

end TauCeti.AlgebraicGeometry
