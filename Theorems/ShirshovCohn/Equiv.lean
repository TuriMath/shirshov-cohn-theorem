import Theorems.ShirshovCohn.A
import Theorems.ShirshovCohn.B

/-!
# Shirshov–Cohn: statements A and B are equivalent (Euler)

Matching, not proving: each direction takes the other statement as a hypothesis and converts
the hypotheses (Jordan axioms, generation, characteristic) and the conclusion (injective
non-unital algebra map into `A⁺` versus injective linear map with `2 f(ab) = f a f b + f b f a`).
-/

namespace TuriMath.ShirshovCohn

theorem char_iff (K : Type) [Field K] : ringChar K ≠ 2 ↔ (2 : K) ≠ 0 := by
  constructor
  · exact Ring.two_ne_zero
  · intro h h2
    apply h
    have := ringChar.Nat.cast_ringChar (R := K)
    rw [h2] at this
    simpa using this

/-- Generation by `{1,x,y}` as non-unital subalgebra = closure of subspaces under `*`. -/
theorem gen_iff (K : Type) [Field K] (J : Type) [NonAssocCommRing J] [Module K J]
    [IsScalarTower K J J] [SMulCommClass K J J] (x y : J) :
    NonUnitalAlgebra.adjoin K ({1, x, y} : Set J) = ⊤ ↔
      ∀ S : Submodule K J, (1 : J) ∈ S → x ∈ S → y ∈ S →
        (∀ a b : J, a ∈ S → b ∈ S → a * b ∈ S) → ∀ z : J, z ∈ S := by
  constructor
  · intro h S h1 hx hy hm z
    let T : NonUnitalSubalgebra K J :=
      { carrier := S
        add_mem' := fun {a b} ha hb => S.add_mem ha hb
        zero_mem' := S.zero_mem
        smul_mem' := fun c a ha => S.smul_mem c ha
        mul_mem' := fun {a b} ha hb => hm a b ha hb }
    have hle : NonUnitalAlgebra.adjoin K ({1, x, y} : Set J) ≤ T := by
      apply NonUnitalAlgebra.adjoin_le
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact h1
      · exact hx
      · exact hy
    have : z ∈ NonUnitalAlgebra.adjoin K ({1, x, y} : Set J) := by rw [h]; trivial
    exact hle this
  · intro h
    let S : Submodule K J :=
      { carrier := NonUnitalAlgebra.adjoin K ({1, x, y} : Set J)
        add_mem' := fun {a b} ha hb => add_mem ha hb
        zero_mem' := zero_mem _
        smul_mem' := fun c a ha => SMulMemClass.smul_mem c ha }
    have hS := h S (NonUnitalAlgebra.subset_adjoin K (by simp))
      (NonUnitalAlgebra.subset_adjoin K (by simp))
      (NonUnitalAlgebra.subset_adjoin K (by simp))
      (fun a b ha hb => mul_mem (S := NonUnitalSubalgebra K J) ha hb)
    rw [eq_top_iff]
    intro z _
    exact hS z

theorem equiv : TuriMath.ShirshovCohn.A.Statement ↔ TuriMath.ShirshovCohn.B.Statement.{0} := by
  constructor
  · intro hA K _ h2 J _ _ _ _ hc hj ⟨x, y, hg⟩
    letI : NonAssocCommRing J := { ‹NonAssocRing J› with mul_comm := hc }
    haveI : IsCommJordan J := ⟨fun a b => by
      rw [hc (a * b) (a * a), hc b (a * a)]; exact hj a b⟩
    have hK : ringChar K ≠ 2 := (char_iff K).2 h2
    obtain ⟨Aa, _, _, f, hf⟩ := hA K hK J ⟨x, y, (gen_iff K J x y).2 hg⟩
    letI := TuriMath.ShirshovCohn.A.invertibleTwo K Aa hK
    refine ⟨Aa, ‹_›, ‹_›, ?_⟩
    let g : J →ₗ[K] Aa :=
      { toFun := fun a => SymAlg.unsym (f a)
        map_add' := fun a b => by simp [map_add, SymAlg.unsym_add]
        map_smul' := fun c a => by simp [SymAlg.unsym_smul] }
    refine ⟨g, fun a b hab => hf (SymAlg.unsym_injective hab), fun a b => ?_⟩
    have h := congrArg SymAlg.unsym (map_mul f a b)
    rw [SymAlg.unsym_mul] at h
    show 2 • SymAlg.unsym (f (a * b)) = _
    rw [h, two_nsmul, ← two_mul, ← mul_assoc, mul_invOf_self, one_mul]
    rfl
  · intro hB K _ hK J _ _ _ _ _ hg
    obtain ⟨x, y, hxy⟩ := hg
    have h2 : (2 : K) ≠ 0 := (char_iff K).1 hK
    obtain ⟨Aa, _, _, g, hg, hrel⟩ := hB K h2 J
      (fun a b => mul_comm a b)
      (fun a b => by
        have := IsCommJordan.lmul_comm_rmul_rmul a b
        rwa [mul_comm (a * b) (a * a), mul_comm b (a * a)] at this)
      ⟨x, y, (gen_iff K J x y).1 hxy⟩
    refine ⟨Aa, ‹_›, ‹_›, ?_⟩
    letI := TuriMath.ShirshovCohn.A.invertibleTwo K Aa hK
    refine ⟨{ toFun := fun a => SymAlg.sym (g a)
              map_smul' := fun c a => by rw [map_smul]; rfl
              map_zero' := by rw [map_zero]; rfl
              map_add' := fun a b => by rw [map_add]; rfl
              map_mul' := fun a b => ?_ }, fun a b hab => hg (SymAlg.sym.injective hab)⟩
    show SymAlg.sym (g (a * b)) = SymAlg.sym (⅟2 * (g a * g b + g b * g a))
    congr 1
    rw [← hrel, two_nsmul, ← two_mul, ← mul_assoc, invOf_mul_self, one_mul]

end TuriMath.ShirshovCohn
