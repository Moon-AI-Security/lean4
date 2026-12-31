import Init

open Lean.Syntax

-- A separator does not count as a digit, including at a chunk boundary.
#guard decodeNatLitVal? "0x" == some 0
#guard decodeNatLitVal? "0X___" == some 0
#guard decodeNatLitVal? "0x_ABC_dEf_" == some 11259375
#guard decodeNatLitVal? "0x000000000000000_0000_00f" == some 15
#guard decodeNatLitVal? "0xFFFFFFFFFFFFFF" == some (2 ^ 56 - 1)
#guard decodeNatLitVal? "0xFFFFFFFFFFFFFFF_" == some (2 ^ 60 - 1)
#guard decodeNatLitVal? "0xFFFFFFFFFFFFFFF_1" == some (2 ^ 64 - 15)
#guard decodeNatLitVal? "0xFFFFFFFFFFFFFF_F_fffffffffffffff" == some (2 ^ 120 - 1)
#guard decodeNatLitVal? "0x1_000000000000000_000000000000000" == some (2 ^ 120)
#guard decodeNatLitVal? "0x_fffffffffffffff_g" == none
#guard decodeNatLitVal? "0x0123456789ABCDEFé" == none
