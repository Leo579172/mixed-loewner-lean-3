import MixedLoewner.PolynomialRay
import MixedLoewner.PuiseuxReality

/-! # Concrete real polynomial slices supply the parity of every terminal packet

The data now name a conjugation-invariant polynomial slice and the complex
disk containing its projected packet. Conservation identifies the total
root mass in this disk with the real face multiplicity. Its distinct real
roots of odd multiplicity are the sign-changing crossings.
-/

noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace MixedLoewner.PolynomialSites

structure SlicePacket where
  projected : ℂ[X]
  realCoefficients : projected.map (starRingEnd ℂ) = projected
  center : ℝ
  radius : ℝ
  positive : 0 < radius

def SlicePacket.roots (s : SlicePacket) : Multiset ℂ :=
  s.projected.roots.filter (fun z => ‖z - (s.center:ℂ)‖ < s.radius)

def SlicePacket.arcs (s : SlicePacket) : ℕ := (PuiseuxSheets.oddRealSites s.roots).card

theorem SlicePacket.parity (s : SlicePacket) : s.arcs % 2 = s.roots.card % 2 :=
  PuiseuxSheets.oddRealSites_parity _ (PuiseuxSheets.disk_packet_conj s.realCoefficients _ _)

/-- For every deep exit, give the disk in a prepared real polynomial slice,
its projected root mass, and the actual crossing charge or signed assignment.
Parity between the number of odd arcs and that mass follows from conjugation. -/
structure SliceTerminals (c : ChartAssembly.Comparisons) (g : ℝ[X]) (d : ℕ)
    (charge : ℝ → ℤ) : Prop where
  zeroExit : ∀ a, 0 < (faceLevel g d 0).rootMultiplicity a →
    (faceLevel g d 1).rootMultiplicity a = 0 →
    ∃ slice : SlicePacket, slice.roots.card = (faceLevel g d 0).rootMultiplicity a ∧
      charge a = ChartAssembly.alternating slice.arcs (posSign (unitValue (faceLevel g d 0) a))
        (posSign ((faceLevel g d 1).eval a))
  assignedExit : ∀ i, 0 < i → i < d → ∀ a, i < (faceLevel g d i).rootMultiplicity a →
    (faceLevel g d (i+1)).rootMultiplicity a = 0 →
    ∃ (slice : SlicePacket) (packet : SignedInduction.Packet),
      slice.roots.card = (faceLevel g d 0).rootMultiplicity a ∧ packet.arcs = slice.arcs ∧
      packet.charge = charge a ∧ packet.rightSign = posSign (unitValue (faceLevel g d 0) a) ∧
      c.assigned packet i (posSign ((faceLevel g d (i+1)).eval a))

theorem SliceTerminals.toFace {c g d charge} (t : SliceTerminals c g d charge) :
    FaceTerminals c g d charge where
  zeroExit a hr hn := by
    obtain ⟨s,hs,hc⟩ := t.zeroExit a hr hn
    exact ⟨s.arcs,by rw [s.parity,hs],hc⟩
  assignedExit i hi hid a hr hn := by
    obtain ⟨s,p,hs,hp,hc,hright,hgrant⟩ := t.assignedExit i hi hid a hr hn
    exact ⟨p,hc,hright,by rw [hp,s.parity,hs],hgrant⟩

end MixedLoewner.PolynomialSites
