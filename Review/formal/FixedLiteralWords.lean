import Review.formal.FixedLiteralExtension
import Review.formal.FixedLiteralFive

/-! Exact fixed-width requests, responses, and lengths in bits. -/

namespace EllipticLogarithm.FixedLiteral
set_option autoImplicit false
set_option maxRecDepth 3000
open ECDLP.Literal (readBits small2 small3 valid2 valid3 P2 Q2 P3 Q3)

def request2 := readBits
  "110101101011010101011000111010101100011010101100011011101100011010101100010101011000110110110101011000101010110001011011010101100010111011000"
def response2 := readBits "1011110011110"

def request3 := readBits
  "110111101011010101011000111010101100011010101100011010101100011010111100010101011000110110110101011000101010110001011011011101100010101011000"
def response3 := readBits "101011000"

def request4 := readBits
  "11010110101011010111011010111011000111010101101010101100011010101101010101100011011101101010101100011010101101011101100010101011010101011000110110110101011010101011000101010110101010110001011011011101101011101100010101011010101011000"
def response4 := readBits "101110110011110"

def request5 := readBits
  "1101110110101101010101111000111010101011000110101010110001101010101100011011101011000101010101100011011011010111011000101010101100010110110101110110001010101011000"
def response5 := readBits "1010110010110"

def requestZeroBase := readBits
  "1101011010110101010110001110101011000110101011000110111011000110101011000101010110001100110101011000101010110001011011010101100010101011000"
def responseZeroBase := readBits "1011000"

def requestZeroTarget := readBits
  "1101011010110101010110001110101011000110101011000110111011000110101011000101010110001101101101010110001010101100010011010101100010101011000"
def responseZeroTarget := readBits "10111100110"

def requestZeroBoth := readBits
  "11010110101101010101100011101010110001101010110001101110110001101010110001010101100011001101010110001010101100010011010101100010101011000"
def responseZeroBoth := readBits "101100110"

theorem input2 : input (monic valid2) small2.curve P2 Q2 = request2 :=
  (input_record valid2 small2.P small2.Q valid2.base valid2.target).trans (by decide +kernel)

theorem input3 : input (monic valid3) small3.curve P3 Q3 = request3 :=
  (input_record valid3 small3.P small3.Q valid3.base valid3.target).trans (by decide +kernel)

theorem input4 : input (monic valid4) small4.curve P4 Q4 = request4 :=
  (input_record valid4 small4.P small4.Q valid4.base valid4.target).trans (by decide +kernel)

theorem input5 : input (monic valid5) small5.curve P5 P5 = request5 :=
  (input_record valid5 small5.P small5.Q valid5.base valid5.target).trans (by decide +kernel)

theorem inputZeroBase : input (monic valid2) small2.curve 0 P2 = requestZeroBase :=
  (input_record valid2 none small2.P trivial valid2.base).trans (by decide +kernel)

theorem inputZeroTarget : input (monic valid2) small2.curve P2 0 = requestZeroTarget :=
  (input_record valid2 small2.P none valid2.base trivial).trans (by decide +kernel)

theorem inputZeroBoth : input (monic valid2) small2.curve 0 0 = requestZeroBoth :=
  (input_record valid2 none none trivial trivial).trans (by decide +kernel)

theorem lengths :
    request2.length = 141 ∧ request3.length = 141 ∧ request4.length = 233 ∧
    request5.length = 163 ∧ requestZeroBase.length = 139 ∧ requestZeroTarget.length = 139 ∧
    requestZeroBoth.length = 137 := by decide +kernel

theorem responses :
    pair (nat 3) (nat 3) = response2 ∧ pair (nat 2) (nat 0) = response3 ∧
    pair (nat 5) (nat 3) = response4 ∧ pair (nat 2) (nat 2) = response5 ∧
    pair (nat 1) (nat 0) = responseZeroBase ∧
    pair (nat 3) (nat 1) = responseZeroTarget ∧
    pair (nat 1) (nat 1) = responseZeroBoth := by decide +kernel

theorem compact_comparison :
    request2 ≠ ECDLP.Literal.tape2 ∧ request3 ≠ ECDLP.Literal.tape3 ∧
    response2 = ECDLP.Literal.answer2 ∧ response3 = ECDLP.Literal.answer3 := by
  decide +kernel

end EllipticLogarithm.FixedLiteral
